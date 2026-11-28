// ring2_hunter_v3.rs (v3.1: + --mode c1, --scale tiny, exact geometric corner pre-filter)
// Compile:
//   rustc -O -C target-cpu=native -C lto=fat -C codegen-units=1 ring2_hunter_v3.rs -o ring2_hunter_v3
// Recommended runs:
//   ./ring2_hunter_v3 --mode c1 --scale small --threads 20
//   ./ring2_hunter_v3 --mode p2 --scale small --threads 20
//   ./ring2_hunter_v3 --mode c1 --scale tiny  --threads 20

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::File;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

const MAX_MOD: usize = 8192;
const MAX_EDGE: usize = 2047;

const DIRS: [(i32, i32); 6] = [
    (0, 1),   // 0: T
    (1, 0),   // 1: TR
    (1, -1),  // 2: BR
    (0, -1),  // 3: B
    (-1, 0),  // 4: BL
    (-1, 1),  // 5: TL
];

const EISEN_DIRS: [(i64, i64); 6] = [
    (1, 0),   // 0: +u0
    (0, 1),   // 1: +u1
    (-1, 1),  // 2: +u2
    (-1, 0),  // 3: -u0
    (0, -1),  // 4: -u1
    (1, -1),  // 5: -u2
];

#[derive(Clone, Copy, Default)]
struct BitSet([u64; 32]);

impl BitSet {
    #[inline(always)]
    fn has(&self, v: i64) -> bool {
        let u = v as usize;
        (self.0[u >> 6] & (1u64 << (u & 63))) != 0
    }
    #[inline(always)]
    fn set(&mut self, v: i64) {
        let u = v as usize;
        self.0[u >> 6] |= 1u64 << (u & 63);
    }
    #[inline(always)]
    fn disjoint(&self, other: &BitSet) -> bool {
        let mut acc = 0u64;
        for i in 0..32 { acc |= self.0[i] & other.0[i]; }
        acc == 0
    }
    #[inline(always)]
    fn union(&self, other: &BitSet) -> BitSet {
        let mut out = [0u64; 32];
        for i in 0..32 { out[i] = self.0[i] | other.0[i]; }
        BitSet(out)
    }
}

struct Rng { s: [u64; 4] }

impl Rng {
    fn new(mut seed: u64) -> Self {
        let mut sm = || {
            seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        Rng { s: [sm(), sm(), sm(), sm()] }
    }
    #[inline(always)]
    fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }
    #[inline(always)]
    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_u64() % ((hi - lo + 1) as u64)) as i64
    }
}

struct Tables {
    spf: Vec<u16>,
    prime_offset: Vec<i32>,
    sqrt_flat: Vec<i16>,
}

impl Tables {
    fn build() -> Self {
        let mut spf = vec![0u16; MAX_MOD + 1];
        for i in 2..=MAX_MOD {
            if spf[i] == 0 {
                spf[i] = i as u16;
                if i * i <= MAX_MOD {
                    let mut j = i * i;
                    while j <= MAX_MOD {
                        if spf[j] == 0 { spf[j] = i as u16; }
                        j += i;
                    }
                }
            }
        }
        let mut prime_offset = vec![-1i32; MAX_MOD + 1];
        let mut sqrt_flat = Vec::with_capacity(3_800_000);
        for p in 3..=MAX_MOD {
            if spf[p] as usize == p {
                let off = sqrt_flat.len();
                prime_offset[p] = off as i32;
                sqrt_flat.resize(off + p, -1i16);
                for w in 0..=(p / 2) {
                    sqrt_flat[off + (w * w) % p] = w as i16;
                }
            }
        }
        Tables { spf, prime_offset, sqrt_flat }
    }
}

#[inline(always)]
fn mod_inv(a: i64, m: i64) -> i64 {
    let (mut t, mut new_t) = (0i64, 1i64);
    let (mut r, mut new_r) = (m, a.rem_euclid(m));
    while new_r != 0 {
        let q = r / new_r;
        let tt = t - q * new_t; t = new_t; new_t = tt;
        let tr = r - q * new_r; r = new_r; new_r = tr;
    }
    if t < 0 { t + m } else { t }
}

#[inline(always)]
fn isqrt_exact(v: i64) -> Option<i64> {
    if v <= 0 { return None; }
    let mut r = (v as f64).sqrt() as i64;
    while (r + 1) * (r + 1) <= v { r += 1; }
    while r * r > v { r -= 1; }
    if r * r == v { Some(r) } else { None }
}

fn solve_quad_mod(tab: &Tables, m: i64, c_val: i64, u_min: i64, u_max: i64, out: &mut Vec<i64>) {
    out.clear();
    if u_min > u_max { return; }
    let big_m = 2 * m;
    if big_m as usize > MAX_MOD {
        let mut u = u_min;
        if ((u * u + c_val) & 1) != 0 { u += 1; }
        while u <= u_max {
            if (u * u + c_val) % big_m == 0 { out.push(u); }
            u += 2;
        }
        return;
    }

    let rhs = (-c_val).rem_euclid(big_m);
    let mut factors: [(i64, u32, i64); 6] = [(0, 0, 0); 6];
    let mut nf = 0usize;
    let mut tmp = big_m as usize;
    while tmp > 1 {
        let p = tab.spf[tmp] as usize;
        let mut k = 0u32;
        let mut pk = 1i64;
        while tmp % p == 0 { tmp /= p; k += 1; pk *= p as i64; }
        factors[nf] = (p as i64, k, pk);
        nf += 1;
    }

    let mut cur_roots = [0i64; 256];
    let mut next_roots = [0i64; 256];
    let mut n_cur = 1usize;
    cur_roots[0] = 0;
    let mut cur_mod = 1i64;
    let mut pp_roots = [0i64; 256];

    for idx in (0..nf).rev() {
        let (p, k, pk) = factors[idx];
        let r = rhs % pk;
        let mut n_pp = 0usize;

        if r == 0 {
            let step = p.pow((k + 1) / 2);
            let cnt = pk / step;
            for j in 0..cnt {
                if n_pp < 256 { pp_roots[n_pp] = j * step; n_pp += 1; }
            }
        } else {
            let mut v = 0u32;
            let mut r_prime = r;
            while r_prime % p == 0 { r_prime /= p; v += 1; }
            if (v & 1) != 0 { return; }
            let h = v / 2;
            let k_prime = k - v;
            let p_h = p.pow(h);
            let pk_prime = p.pow(k_prime);
            let lift_step = p.pow(k - h);

            if p == 2 {
                let mut base = [0i64; 4];
                let n_base: usize;
                if k_prime == 1 {
                    base[0] = 1; n_base = 1;
                } else if k_prime == 2 {
                    if (r_prime & 3) != 1 { return; }
                    base[0] = 1; base[1] = 3; n_base = 2;
                } else {
                    if (r_prime & 7) != 1 { return; }
                    let mut w = 1i64;
                    for t in 3..k_prime {
                        let mask = (1i64 << (t + 1)) - 1;
                        if ((w * w - r_prime) & mask) != 0 { w += 1i64 << (t - 1); }
                    }
                    let half = 1i64 << (k_prime - 1);
                    base[0] = w;
                    base[1] = pk_prime - w;
                    base[2] = (w + half) & (pk_prime - 1);
                    base[3] = (half - w).rem_euclid(pk_prime);
                    n_base = 4;
                }
                for bi in 0..n_base {
                    let b0 = base[bi] * p_h;
                    for j in 0..p_h {
                        if n_pp < 256 { pp_roots[n_pp] = b0 + j * lift_step; n_pp += 1; }
                    }
                }
            } else {
                let off = tab.prime_offset[p as usize] as usize;
                let w0 = tab.sqrt_flat[off + (r_prime % p) as usize];
                if w0 < 0 { return; }
                let mut w = w0 as i64;
                let mut p_t = p;
                for _t in 1..k_prime {
                    let diff = ((r_prime - w * w) / p_t).rem_euclid(p);
                    let inv2w = mod_inv((2 * w) % p, p);
                    let s = (diff * inv2w) % p;
                    w += s * p_t;
                    p_t *= p;
                }
                for &bw in &[w, pk_prime - w] {
                    let b0 = bw * p_h;
                    for j in 0..p_h {
                        if n_pp < 256 { pp_roots[n_pp] = b0 + j * lift_step; n_pp += 1; }
                    }
                }
            }
        }

        if cur_mod == 1 {
            for i in 0..n_pp { cur_roots[i] = pp_roots[i]; }
            n_cur = n_pp;
            cur_mod = pk;
        } else {
            let inv = mod_inv(cur_mod, pk);
            let mut n_next = 0usize;
            for i in 0..n_cur {
                let a = cur_roots[i];
                for j in 0..n_pp {
                    if n_next < 256 {
                        let b = pp_roots[j];
                        let t = ((b - a).rem_euclid(pk) * inv) % pk;
                        next_roots[n_next] = a + cur_mod * t;
                        n_next += 1;
                    }
                }
            }
            for i in 0..n_next { cur_roots[i] = next_roots[i]; }
            n_cur = n_next;
            cur_mod *= pk;
        }
    }

    for i in 0..n_cur {
        let u = cur_roots[i];
        if u >= u_min && u <= u_max { out.push(u); }
    }
}

fn self_test_tables(tab: &Tables) {
    let mut rng = Rng::new(0xDEAD_BEEF_CAFE_BABE);
    let mut out = Vec::new();
    for &m in &[4, 8, 9, 12, 16, 25, 27, 36, 48, 55, 64, 72, 100, 128, 216, 360] {
        for _ in 0..16 {
            let c_val = rng.range(-50000, 50000);
            solve_quad_mod(tab, m, c_val, 1, m - 1, &mut out);
            out.sort_unstable();
            let mut brute = Vec::new();
            for u in 1..m {
                if (u * u + c_val) % (2 * m) == 0 { brute.push(u); }
            }
            assert_eq!(out, brute);
        }
    }
}

#[derive(Clone, Copy)]
struct Trans { x: i64, y: i64, u: i64, o1: i64, o2: i64 }

#[derive(Clone, Copy)]
struct BridgeSol { y: i64, u: i64, o1: i64, o2: i64, bits: BitSet }

#[derive(Clone, Copy)]
struct CornerSol { x: i64, y: i64, u: i64, o1: i64, o2: i64, closed: bool, bits: BitSet }

#[derive(Clone)]
struct Ring2Solution {
    e: [i64; 6],
    area_a: i64,
    spokes: [i64; 6],
    t: [Trans; 6],
    bridges: [Option<BridgeSol>; 6],
    corners: [Option<CornerSol>; 6],
    total_pieces: usize,
    closed_corners: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SearchMode {
    P2, // B1, B2, B4, B5 in Ring 1 (max pieces & closed corners)
    C1, // B1, B2, B4, B5 + C2 closed in Ring 1 (every flower has >= 1 closed corner!)
    P1, // B1, B2, B4, B5 + C2 & C5 closed in Ring 1 (every flower has >= 2 closed corners!)
}

#[derive(Clone, Copy)]
struct ScaleCfg {
    base_min: i64,
    base_max: i64,
    max_k: i64,
    min_edge: i64,
    r1_s_mult: f64,
    r1_s_cap: i64,
}

#[inline(always)]
fn calc_area(l: &[i64; 6]) -> i64 {
    let big = l[0] + l[1] + l[5];
    big * big - l[1] * l[1] - l[5] * l[5] - l[3] * l[3]
}

fn sample_center(rng: &mut Rng, cfg: &ScaleCfg) -> Option<([i64; 6], i64, BitSet)> {
    for _ in 0..32 {
        let mut k0 = rng.range(1, cfg.max_k);
        if (rng.next_u64() & 1) != 0 { k0 = -k0; }
        let e4 = rng.range(cfg.base_min, cfg.base_max);
        let e2 = rng.range(cfg.base_min, cfg.base_max);
        let e6 = rng.range(cfg.base_min, cfg.base_max);
        let e1 = e4 + k0;
        let e5 = e2 + k0;
        let e3 = e6 + k0;
        if e1 < cfg.min_edge || e3 < cfg.min_edge || e5 < cfg.min_edge { continue; }
        let arr = [e1, e2, e3, e4, e5, e6];
        let a = calc_area(&arr);
        if (a & 3) == 1 { continue; }
        let mut bits = BitSet::default();
        let mut dup = false;
        for &v in &arr {
            if v > MAX_EDGE as i64 || bits.has(v) { dup = true; break; }
            bits.set(v);
        }
        if dup { continue; }
        return Some((arr, a, bits));
    }
    None
}

struct BridgeCache {
    map: HashMap<u32, usize>,
    arena: Vec<Vec<BridgeSol>>,
    used_len: usize,
}

impl BridgeCache {
    fn new() -> Self {
        BridgeCache {
            map: HashMap::with_capacity(512),
            arena: Vec::with_capacity(512),
            used_len: 0,
        }
    }
    fn clear(&mut self) {
        self.map.clear();
        self.used_len = 0;
    }
    fn get_or_build(
        &mut self,
        tab: &Tables,
        a: i64,
        b: i64,
        area_a: i64,
        center_bits: &BitSet,
        min_edge: i64,
        u_buf: &mut Vec<i64>,
        pruned_2ab: &mut u64,
    ) -> usize {
        let key = ((a as u32) << 12) | (b as u32);
        if let Some(&idx) = self.map.get(&key) { return idx; }
        let idx = self.used_len;
        self.used_len += 1;
        if idx == self.arena.len() { self.arena.push(Vec::new()); } else { self.arena[idx].clear(); }
        self.map.insert(key, idx);

        if 2 * a * b >= area_a {
            *pruned_2ab += 1;
            return idx;
        }

        let out = &mut self.arena[idx];
        let max_e = MAX_EDGE as i64;
        let m = a + b;
        let d = 2 * m;
        let c_val = area_a - a * a - 2 * a * b;
        let min_u2 = d * min_edge - c_val;
        let max_u2 = d * max_e - c_val;
        if max_u2 < 1 { return idx; }
        let mut u_min = if min_u2 > 1 { (min_u2 as f64).sqrt().ceil() as i64 } else { 1 };
        if u_min < min_edge { u_min = min_edge; }
        let u_max = (m - min_edge).min((max_u2 as f64).sqrt().floor() as i64);
        if u_min > u_max { return idx; }

        solve_quad_mod(tab, m, c_val, u_min, u_max, u_buf);
        for &u in u_buf.iter() {
            let y = (u * u + c_val) / d;
            if y < min_edge || y > max_e || u > max_e { continue; }
            let o1 = b + a - u;
            let o2 = y + a - u;
            if o1 < min_edge || o2 < min_edge || o1 > max_e || o2 > max_e { continue; }
            if y == u || o1 == u || o1 == y || o2 == u || o2 == y || o2 == o1 { continue; }
            if y == a || y == b || u == a || u == b || o1 == a || o1 == b || o2 == a || o2 == b { continue; }
            if center_bits.has(y) || center_bits.has(u) || center_bits.has(o1) || center_bits.has(o2) { continue; }
            let mut bits = BitSet::default();
            bits.set(y); bits.set(u); bits.set(o1); bits.set(o2);
            out.push(BridgeSol { y, u, o1, o2, bits });
        }
        idx
    }
}

// EXACT geometric feasibility condition for closed corner (x_c, e_c, y_c) before sqrt!
#[inline(always)]
fn corner_geom_possible(x_c: i64, e_c: i64, y_c: i64, area_a: i64) -> bool {
    2 * y_c * (e_c + x_c) - x_c * x_c < area_a
    && 2 * x_c * (e_c + y_c) - y_c * y_c < area_a
}

#[inline(always)]
fn check_closed_corner(
    x_c: i64,
    e_c: i64,
    y_c: i64,
    area_a: i64,
    used: &BitSet,
    min_edge: i64,
    geom_checks: &mut u64,
) -> Option<CornerSol> {
    if !corner_geom_possible(x_c, e_c, y_c, area_a) {
        return None;
    }
    *geom_checks += 1;
    let v = e_c * e_c + 2 * e_c * (x_c + y_c) + 2 * x_c * y_c - area_a;
    let u_c = isqrt_exact(v)?;
    let max_e = MAX_EDGE as i64;
    if u_c < min_edge || u_c > max_e { return None; }
    let o1_c = x_c + e_c - u_c;
    let o2_c = y_c + e_c - u_c;
    if o1_c < min_edge || o2_c < min_edge || o1_c > max_e || o2_c > max_e { return None; }
    if u_c == o1_c || u_c == o2_c || o1_c == o2_c { return None; }
    if used.has(u_c) || used.has(o1_c) || used.has(o2_c) { return None; }
    let mut bits = BitSet::default();
    bits.set(u_c); bits.set(o1_c); bits.set(o2_c);
    Some(CornerSol { x: x_c, y: y_c, u: u_c, o1: o1_c, o2: o2_c, closed: true, bits })
}

fn find_open_corner_sols(
    tab: &Tables,
    e_c: i64,
    known_side: i64,
    known_is_x: bool,
    area_a: i64,
    used: &BitSet,
    min_edge: i64,
    u_buf: &mut Vec<i64>,
    out: &mut Vec<CornerSol>,
) {
    out.clear();
    if 2 * e_c * known_side >= area_a { return; }
    let max_e = MAX_EDGE as i64;
    let m = e_c + known_side;
    let d = 2 * m;
    let c_val = area_a - e_c * e_c - 2 * e_c * known_side;
    let min_u2 = d * min_edge - c_val;
    let max_u2 = d * max_e - c_val;
    if max_u2 < 1 { return; }
    let mut u_min = if min_u2 > 1 { (min_u2 as f64).sqrt().ceil() as i64 } else { 1 };
    if u_min < min_edge { u_min = min_edge; }
    let u_max = (m - min_edge).min((max_u2 as f64).sqrt().floor() as i64);
    if u_min > u_max { return; }

    solve_quad_mod(tab, m, c_val, u_min, u_max, u_buf);
    for &u in u_buf.iter() {
        let other = (u * u + c_val) / d;
        if other < min_edge || other > max_e || u > max_e { continue; }
        let (x, y) = if known_is_x { (known_side, other) } else { (other, known_side) };
        let o1 = x + e_c - u;
        let o2 = y + e_c - u;
        if o1 < min_edge || o2 < min_edge || o1 > max_e || o2 > max_e { continue; }
        if other == u || o1 == u || o1 == other || o2 == u || o2 == other || o2 == o1 { continue; }
        if used.has(other) || used.has(u) || used.has(o1) || used.has(o2) { continue; }
        let mut bits = BitSet::default();
        bits.set(other); bits.set(u); bits.set(o1); bits.set(o2);
        out.push(CornerSol { x, y, u, o1, o2, closed: false, bits });
    }
}

fn build_mask_order() -> Vec<(u8, usize, usize, usize, usize)> {
    let mut list = Vec::with_capacity(64);
    for mask in 1u8..64u8 {
        let b_cnt = mask.count_ones() as usize;
        let mut c_closed = 0usize;
        let mut c_open = 0usize;
        for i in 0..6 {
            let l = ((mask >> ((i + 5) % 6)) & 1) != 0;
            let r = ((mask >> i) & 1) != 0;
            if l && r { c_closed += 1; } else if l || r { c_open += 1; }
        }
        list.push((mask, b_cnt, c_closed, c_open, 7 + b_cnt + c_closed + c_open));
    }
    list.sort_by(|a, b| b.4.cmp(&a.4).then(b.2.cmp(&a.2)));
    list
}

fn evaluate_ring2_graph(
    tab: &Tables,
    mask_order: &[(u8, usize, usize, usize, usize)],
                        e: [i64; 6],
                        area_a: i64,
                        spokes: [i64; 6],
                        t: [Trans; 6],
                        base_bits: &BitSet,
                        b_raw: [&[BridgeSol]; 6],
                        min_edge: i64,
                        cur_best_p: usize,
                        cur_best_c: usize,
                        u_buf: &mut Vec<i64>,
                        closed_checks: &mut u64,
) -> Option<Ring2Solution> {
    let mut b_list: [Vec<BridgeSol>; 6] = Default::default();
    let mut avail_mask = 0u8;
    for i in 0..6 {
        for &bs in b_raw[i] {
            if base_bits.disjoint(&bs.bits) { b_list[i].push(bs); }
        }
        if !b_list[i].is_empty() { avail_mask |= 1 << i; }
    }

    let mut compat: [Vec<Vec<Option<CornerSol>>>; 6] = Default::default();
    let mut any_compat = [false; 6];
    for i in 0..6 {
        let left_i = (i + 5) % 6;
        let nl = b_list[left_i].len();
        let nr = b_list[i].len();
        let mut mat = vec![vec![None; nr]; nl];
        for li in 0..nl {
            let bl = b_list[left_i][li];
            for ri in 0..nr {
                let br = b_list[i][ri];
                if !bl.bits.disjoint(&br.bits) { continue; }
                let comb = base_bits.union(&bl.bits).union(&br.bits);
                if let Some(cs) = check_closed_corner(bl.o2, t[i].u, br.y, area_a, &comb, min_edge, closed_checks) {
                    mat[li][ri] = Some(cs);
                    any_compat[i] = true;
                }
            }
        }
        compat[i] = mat;
    }

    // Fast 19-cell detector via fixed-point pruning
    if any_compat.iter().all(|&x| x) {
        let mut alive: [Vec<bool>; 6] = Default::default();
        for i in 0..6 { alive[i] = vec![true; b_list[i].len()]; }
        let mut changed = true;
        while changed {
            changed = false;
            for i in 0..6 {
                let prev_i = (i + 5) % 6;
                let next_i = (i + 1) % 6;
                for bi in 0..b_list[i].len() {
                    if !alive[i][bi] { continue; }
                    let has_in = (0..b_list[prev_i].len()).any(|pi| alive[prev_i][pi] && compat[i][pi][bi].is_some());
                    let has_out = (0..b_list[next_i].len()).any(|ni| alive[next_i][ni] && compat[next_i][bi][ni].is_some());
                    if !has_in || !has_out { alive[i][bi] = false; changed = true; }
                }
            }
        }
        if alive.iter().all(|v| v.iter().any(|&a| a)) {
            for b0 in 0..b_list[0].len() {
                if !alive[0][b0] { continue; }
                let u0 = base_bits.union(&b_list[0][b0].bits);
                for b1 in 0..b_list[1].len() {
                    if !alive[1][b1] { continue; }
                    let Some(c1) = compat[1][b0][b1] else { continue };
                    if !u0.disjoint(&b_list[1][b1].bits) || !u0.disjoint(&c1.bits) { continue; }
                    let u1 = u0.union(&b_list[1][b1].bits).union(&c1.bits);
                    for b2 in 0..b_list[2].len() {
                        if !alive[2][b2] { continue; }
                        let Some(c2) = compat[2][b1][b2] else { continue };
                        if !u1.disjoint(&b_list[2][b2].bits) || !u1.disjoint(&c2.bits) { continue; }
                        let u2 = u1.union(&b_list[2][b2].bits).union(&c2.bits);
                        for b3 in 0..b_list[3].len() {
                            if !alive[3][b3] { continue; }
                            let Some(c3) = compat[3][b2][b3] else { continue };
                            if !u2.disjoint(&b_list[3][b3].bits) || !u2.disjoint(&c3.bits) { continue; }
                            let u3 = u2.union(&b_list[3][b3].bits).union(&c3.bits);
                            for b4 in 0..b_list[4].len() {
                                if !alive[4][b4] { continue; }
                                let Some(c4) = compat[4][b3][b4] else { continue };
                                if !u3.disjoint(&b_list[4][b4].bits) || !u3.disjoint(&c4.bits) { continue; }
                                let u4 = u3.union(&b_list[4][b4].bits).union(&c4.bits);
                                for b5 in 0..b_list[5].len() {
                                    if !alive[5][b5] { continue; }
                                    let Some(c5) = compat[5][b4][b5] else { continue };
                                    let Some(c0) = compat[0][b5][b0] else { continue };
                                    if !u4.disjoint(&b_list[5][b5].bits) || !u4.disjoint(&c5.bits) { continue; }
                                    let u5 = u4.union(&b_list[5][b5].bits).union(&c5.bits);
                                    if !u5.disjoint(&c0.bits) { continue; }
                                    return Some(Ring2Solution {
                                        e, area_a, spokes, t,
                                        bridges: [
                                            Some(b_list[0][b0]), Some(b_list[1][b1]), Some(b_list[2][b2]),
                                                Some(b_list[3][b3]), Some(b_list[4][b4]), Some(b_list[5][b5]),
                                        ],
                                        corners: [Some(c0), Some(c1), Some(c2), Some(c3), Some(c4), Some(c5)],
                                                total_pieces: 19,
                                                closed_corners: 6,
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut best_local: Option<Ring2Solution> = None;
    let mut best_p = cur_best_p;
    let mut best_c = cur_best_c;
    let mut open_bufs: [Vec<CornerSol>; 6] = Default::default();

    fn dfs_open(
        open_idx: &[usize], pos: usize, open_bufs: &[Vec<CornerSol>; 6],
        used: BitSet, cur: &mut [Option<CornerSol>; 6], placed: usize,
        best_open: &mut usize, best_cur: &mut [Option<CornerSol>; 6],
    ) {
        if placed + (open_idx.len() - pos) <= *best_open { return; }
        if pos == open_idx.len() {
            if placed > *best_open { *best_open = placed; *best_cur = *cur; }
            return;
        }
        let ci = open_idx[pos];
        for cs in &open_bufs[ci] {
            if used.disjoint(&cs.bits) {
                cur[ci] = Some(*cs);
                dfs_open(open_idx, pos + 1, open_bufs, used.union(&cs.bits), cur, placed + 1, best_open, best_cur);
                cur[ci] = None;
                if *best_open == open_idx.len() { return; }
            }
        }
        dfs_open(open_idx, pos + 1, open_bufs, used, cur, placed, best_open, best_cur);
    }

    struct Ctx<'a> {
        tab: &'a Tables,
        e: [i64; 6],
        area_a: i64,
        spokes: [i64; 6],
        t: [Trans; 6],
        b_list: &'a [Vec<BridgeSol>; 6],
        compat: &'a [Vec<Vec<Option<CornerSol>>>; 6],
        min_edge: i64,
        u_buf: &'a mut Vec<i64>,
        open_bufs: &'a mut [Vec<CornerSol>; 6],
        best_local: &'a mut Option<Ring2Solution>,
        best_p: &'a mut usize,
        best_c: &'a mut usize,
    }

    fn dfs_mask(ctx: &mut Ctx, mask: u8, idx: usize, chosen_idx: &mut [Option<usize>; 6], used: BitSet, placed_b: usize) {
        if idx == 6 {
            let mut cur_used = used;
            let mut corners: [Option<CornerSol>; 6] = [None; 6];
            let mut closed_cnt = 0usize;

            for i in 0..6 {
                if let (Some(li), Some(ri)) = (chosen_idx[(i + 5) % 6], chosen_idx[i]) {
                    if let Some(cs) = ctx.compat[i][li][ri] {
                        if cur_used.disjoint(&cs.bits) {
                            cur_used = cur_used.union(&cs.bits);
                            corners[i] = Some(cs);
                            closed_cnt += 1;
                        }
                    }
                }
            }

            let mut open_slots = [0usize; 6];
            let mut n_open = 0usize;
            for i in 0..6 {
                if chosen_idx[(i + 5) % 6].is_some() ^ chosen_idx[i].is_some() {
                    open_slots[n_open] = i;
                    n_open += 1;
                }
            }

            if 7 + placed_b + closed_cnt + n_open < *ctx.best_p && closed_cnt <= *ctx.best_c { return; }

            let mut valid_open = [0usize; 6];
            let mut n_valid = 0usize;
            for k in 0..n_open {
                let ci = open_slots[k];
                match (chosen_idx[(ci + 5) % 6], chosen_idx[ci]) {
                    (Some(li), None) => {
                        let bl = ctx.b_list[(ci + 5) % 6][li];
                        find_open_corner_sols(ctx.tab, ctx.t[ci].u, bl.o2, true, ctx.area_a, &cur_used, ctx.min_edge, ctx.u_buf, &mut ctx.open_bufs[ci]);
                    }
                    (None, Some(ri)) => {
                        let br = ctx.b_list[ci][ri];
                        find_open_corner_sols(ctx.tab, ctx.t[ci].u, br.y, false, ctx.area_a, &cur_used, ctx.min_edge, ctx.u_buf, &mut ctx.open_bufs[ci]);
                    }
                    _ => {}
                }
                if !ctx.open_bufs[ci].is_empty() {
                    valid_open[n_valid] = ci;
                    n_valid += 1;
                }
            }

            let mut best_open = 0usize;
            let mut best_corners = corners;
            if n_valid > 0 {
                let mut tmp = corners;
                dfs_open(&valid_open[..n_valid], 0, ctx.open_bufs, cur_used, &mut tmp, 0, &mut best_open, &mut best_corners);
            }

            let total = 7 + placed_b + closed_cnt + best_open;
            if total > *ctx.best_p || closed_cnt > *ctx.best_c || (total == *ctx.best_p && closed_cnt >= *ctx.best_c && ctx.best_local.is_none()) {
                if total > *ctx.best_p { *ctx.best_p = total; }
                if closed_cnt > *ctx.best_c { *ctx.best_c = closed_cnt; }
                let mut bridges = [None; 6];
                for i in 0..6 {
                    if let Some(bi) = chosen_idx[i] { bridges[i] = Some(ctx.b_list[i][bi]); }
                }
                *ctx.best_local = Some(Ring2Solution {
                    e: ctx.e, area_a: ctx.area_a, spokes: ctx.spokes, t: ctx.t,
                    bridges, corners: best_corners, total_pieces: total, closed_corners: closed_cnt,
                });
            }
            return;
        }

        if (mask & (1 << idx)) == 0 {
            chosen_idx[idx] = None;
            dfs_mask(ctx, mask, idx + 1, chosen_idx, used, placed_b);
            return;
        }
        for bi in 0..ctx.b_list[idx].len() {
            let bs = ctx.b_list[idx][bi];
            if used.disjoint(&bs.bits) {
                chosen_idx[idx] = Some(bi);
                dfs_mask(ctx, mask, idx + 1, chosen_idx, used.union(&bs.bits), placed_b + 1);
            }
        }
        chosen_idx[idx] = None;
    }

    let mut ctx = Ctx {
        tab, e, area_a, spokes, t,
        b_list: &b_list, compat: &compat, min_edge,
        u_buf, open_bufs: &mut open_bufs,
        best_local: &mut best_local, best_p: &mut best_p, best_c: &mut best_c,
    };

    for &(mask, b_cnt, _cc, c_open, _mt) in mask_order {
        if (mask & avail_mask) != mask { continue; }
        let mut real_max_closed = 0usize;
        for i in 0..6 {
            if ((mask >> ((i + 5) % 6)) & 1) != 0 && ((mask >> i) & 1) != 0 && any_compat[i] {
                real_max_closed += 1;
            }
        }
        if 7 + b_cnt + real_max_closed + c_open < *ctx.best_p && real_max_closed <= *ctx.best_c {
            continue;
        }
        let mut chosen_idx = [None; 6];
        dfs_mask(&mut ctx, mask, 0, &mut chosen_idx, *base_bits, 0);
    }

    best_local
}

struct ExactHex {
    label: String,
    kind: &'static str,
    q: i32,
    r: i32,
    l: [i64; 6],
    verts: [(i64, i64); 6],
}

enum VerifyErr { Overlap, Fatal(String) }

fn verify_exact_eisenstein(sol: &Ring2Solution) -> Result<(Vec<ExactHex>, usize), VerifyErr> {
    let rel_verts = |l: &[i64; 6]| -> Result<[(i64, i64); 6], VerifyErr> {
        let mut v = [(0i64, 0i64); 6];
        let mut cur = (0i64, 0i64);
        for i in 0..6 {
            v[i] = cur;
            cur = (cur.0 + l[i] * EISEN_DIRS[i].0, cur.1 + l[i] * EISEN_DIRS[i].1);
        }
        if cur != (0, 0) { return Err(VerifyErr::Fatal(format!("Closure err {:?}", cur))); }
        Ok(v)
    };

    let mut defs: Vec<(String, &'static str, i32, i32, [i64; 6])> = Vec::new();
    defs.push(("H0".into(), "center", 0, 0, sol.e));
    for i in 0..6 {
        let mut l = [0i64; 6];
        l[(i + 3) % 6] = sol.e[i];
        l[(i + 4) % 6] = sol.spokes[i];
        l[(i + 2) % 6] = sol.spokes[(i + 1) % 6];
        l[i] = sol.t[i].u;
        l[(i + 1) % 6] = sol.t[i].o1;
        l[(i + 5) % 6] = sol.t[i].o2;
        defs.push((format!("H{}", i + 1), "ring1", DIRS[i].0, DIRS[i].1, l));
    }
    for i in 0..6 {
        if let Some(b) = sol.bridges[i] {
            let mut l = [0i64; 6];
            l[(i + 4) % 6] = sol.t[i].o1;
            l[(i + 3) % 6] = sol.t[(i + 1) % 6].o2;
            l[(i + 5) % 6] = b.y;
            l[(i + 1) % 6] = b.u;
            l[i] = b.o1;
            l[(i + 2) % 6] = b.o2;
            defs.push((format!("B{}", i + 1), "bridge", DIRS[i].0 + DIRS[(i + 1) % 6].0, DIRS[i].1 + DIRS[(i + 1) % 6].1, l));
        }
    }
    for i in 0..6 {
        if let Some(c) = sol.corners[i] {
            let mut l = [0i64; 6];
            l[(i + 3) % 6] = sol.t[i].u;
            l[(i + 4) % 6] = c.x;
            l[(i + 2) % 6] = c.y;
            l[i] = c.u;
            l[(i + 1) % 6] = c.o1;
            l[(i + 5) % 6] = c.o2;
            defs.push((format!("C{}", i + 1), if c.closed { "closed_corner" } else { "open_corner" }, 2 * DIRS[i].0, 2 * DIRS[i].1, l));
        }
    }

    let mut placed_map: HashMap<(i32, i32), usize> = HashMap::new();
    let mut placed: Vec<ExactHex> = Vec::with_capacity(defs.len());

    for (idx, (label, kind, q, r, l)) in defs.into_iter().enumerate() {
        for &side in &l { if side <= 0 { return Err(VerifyErr::Fatal("side<=0".into())); } }
        let rel = rel_verts(&l)?;
        let v_tl = if idx == 0 {
            (0i64, 0i64)
        } else {
            let mut anc_tl: Option<(i64, i64)> = None;
            for d in 0..6 {
                if let Some(&nb_i) = placed_map.get(&(q + DIRS[d].0, r + DIRS[d].1)) {
                    let nb = &placed[nb_i];
                    let opp = (d + 3) % 6;
                    if nb.l[opp] != l[d] { return Err(VerifyErr::Fatal("edge mismatch".into())); }
                    let anc = nb.verts[(opp + 1) % 6];
                    let cand = (anc.0 - rel[d].0, anc.1 - rel[d].1);
                    if let Some(prev) = anc_tl {
                        if prev != cand { return Err(VerifyErr::Fatal("vertex mismatch".into())); }
                    } else { anc_tl = Some(cand); }
                }
            }
            anc_tl.ok_or_else(|| VerifyErr::Fatal("unattached".into()))?
        };
        let mut verts = [(0i64, 0i64); 6];
        for i in 0..6 { verts[i] = (rel[i].0 + v_tl.0, rel[i].1 + v_tl.1); }
        let mut shoelace = 0i64;
        for i in 0..6 {
            let a = verts[i]; let b = verts[(i + 1) % 6];
            shoelace += a.0 * b.1 - b.0 * a.1;
        }
        if shoelace.abs() != sol.area_a { return Err(VerifyErr::Fatal("shoelace mismatch".into())); }
        placed_map.insert((q, r), placed.len());
        placed.push(ExactHex { label, kind, q, r, l, verts });
    }

    let mut sat: Vec<[i64; 6]> = Vec::with_capacity(placed.len());
    for h in &placed {
        let mut b = [i64::MAX, i64::MIN, i64::MAX, i64::MIN, i64::MAX, i64::MIN];
        for &(ix, iy) in &h.verts {
            let s = ix + iy;
            b[0] = b[0].min(iy); b[1] = b[1].max(iy);
            b[2] = b[2].min(ix); b[3] = b[3].max(ix);
            b[4] = b[4].min(s);  b[5] = b[5].max(s);
        }
        sat.push(b);
    }
    for i in 0..sat.len() {
        for j in (i + 1)..sat.len() {
            let a = sat[i]; let b = sat[j];
            if a[1] > b[0] && b[1] > a[0] && a[3] > b[2] && b[3] > a[2] && a[5] > b[4] && b[5] > a[4] {
                return Err(VerifyErr::Overlap);
            }
        }
    }

    let mut canon_edges: HashMap<((i64, i64), (i64, i64)), i64> = HashMap::new();
    for h in &placed {
        for i in 0..6 {
            let a = h.verts[i]; let b = h.verts[(i + 1) % 6];
            let key = if a < b { (a, b) } else { (b, a) };
            if let Some(&prev) = canon_edges.get(&key) {
                if prev != h.l[i] { return Err(VerifyErr::Fatal("canon edge mismatch".into())); }
            } else { canon_edges.insert(key, h.l[i]); }
        }
    }
    let mut uniq = HashSet::new();
    for &len in canon_edges.values() {
        if !uniq.insert(len) { return Err(VerifyErr::Fatal(format!("dup edge {}", len))); }
    }
    Ok((placed, canon_edges.len()))
}

fn to_xy(p: (i64, i64)) -> (f64, f64) {
    let sqrt3_2 = 3.0f64.sqrt() / 2.0;
    (p.0 as f64 + 0.5 * p.1 as f64, sqrt3_2 * p.1 as f64)
}

fn write_svg_and_cert(svg_name: &str, cert_name: &str, placed: &[ExactHex], area_a: i64, closed: usize, edges_cnt: usize) {
    if let Ok(mut cf) = File::create(cert_name) {
        let _ = writeln!(cf, "# EIH-EA-U Exact Eisenstein Solution Certificate");
        let _ = writeln!(cf, "pieces={} closed_corners={} unique_edges={} area_A={}", placed.len(), closed, edges_cnt, area_a);
        for h in placed {
            let _ = writeln!(
                cf,
                "{} q={} r={} kind={} L=[{},{},{},{},{},{}] eisenstein_verts=[({},{});({},{});({},{});({},{});({},{});({},{})]",
                             h.label, h.q, h.r, h.kind,
                             h.l[0], h.l[1], h.l[2], h.l[3], h.l[4], h.l[5],
                             h.verts[0].0, h.verts[0].1, h.verts[1].0, h.verts[1].1,
                             h.verts[2].0, h.verts[2].1, h.verts[3].0, h.verts[3].1,
                             h.verts[4].0, h.verts[4].1, h.verts[5].0, h.verts[5].1
            );
        }
    }

    let mut min_x = f64::INFINITY; let mut max_x = f64::NEG_INFINITY;
    let mut min_y = f64::INFINITY; let mut max_y = f64::NEG_INFINITY;
    let mut sum_l = 0.0; let mut cnt_l = 0.0;
    for h in placed {
        for &p in &h.verts {
            let (x, y) = to_xy(p);
            min_x = min_x.min(x); max_x = max_x.max(x);
            min_y = min_y.min(y); max_y = max_y.max(y);
        }
        for &len in &h.l { sum_l += len as f64; cnt_l += 1.0; }
    }
    let avg_l = sum_l / cnt_l;
    let pad = avg_l * 0.85;
    let stroke_w = (avg_l * 0.025).max(0.5);
    let base_fs = avg_l * 0.165;

    let Ok(mut f) = File::create(svg_name) else { return };
    let _ = writeln!(
        f,
        r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="{:.2} {:.2} {:.2} {:.2}" style="background:#0b1120">"##,
        min_x - pad, min_y - pad, (max_x - min_x) + 2.0 * pad, (max_y - min_y) + 2.0 * pad
    );
    let _ = writeln!(
        f,
        r##"<style>
        .lbl {{ font-family: monospace; font-weight: 700; fill: #f8fafc; stroke: #080d19; paint-order: stroke; text-anchor: middle; dominant-baseline: central; }}
        .tag {{ font-family: sans-serif; font-weight: 700; fill: #f8fafc; stroke: #080d19; paint-order: stroke; text-anchor: middle; dominant-baseline: central; }}
        </style>"##
    );

    for h in placed {
        let fill = match h.kind {
            "center" => "#38bdf8",
            "ring1" => "#34d399",
            "bridge" => "#a78bfa",
            "closed_corner" => "#facc15",
            _ => "#fb923c",
        };
        let opacity = if h.kind == "closed_corner" { "0.52" } else { "0.32" };
        let pts: Vec<String> = h.verts.iter().map(|&p| { let (x, y) = to_xy(p); format!("{:.2},{:.2}", x, y) }).collect();
        let _ = writeln!(
            f,
            r##"<polygon points="{}" fill="{}" fill-opacity="{}" stroke="#cbd5e1" stroke-width="{:.2}" stroke-linejoin="round"/>"##,
            pts.join(" "), fill, opacity, stroke_w
        );
    }

    let mut drawn: HashSet<((i64, i64), (i64, i64))> = HashSet::new();
    for h in placed {
        for i in 0..6 {
            let a = h.verts[i]; let b = h.verts[(i + 1) % 6];
            let key = if a < b { (a, b) } else { (b, a) };
            if !drawn.insert(key) { continue; }
            let (ax, ay) = to_xy(a); let (bx, by) = to_xy(b);
            let mx = (ax + bx) * 0.5; let my = (ay + by) * 0.5;
            let rot = if i == 0 || i == 3 { 0 } else if i == 1 || i == 4 { 60 } else { -60 };
            let fs = (h.l[i] as f64 * 0.40).min(base_fs).max(base_fs * 0.42);
            let _ = writeln!(
                f,
                r##"<text class="lbl" x="{:.2}" y="{:.2}" font-size="{:.2}" stroke-width="{:.2}" transform="rotate({} {:.2} {:.2})">{}</text>"##,
                             mx, my, fs, fs * 0.3, rot, mx, my, h.l[i]
            );
        }
        let mut cx = 0.0; let mut cy = 0.0;
        for &p in &h.verts { let (x, y) = to_xy(p); cx += x; cy += y; }
        cx /= 6.0; cy /= 6.0;
        let _ = writeln!(
            f,
            r##"<text class="tag" x="{:.2}" y="{:.2}" font-size="{:.2}" stroke-width="{:.2}">{}</text>"##,
            cx, cy, base_fs * 1.1, base_fs * 0.28, h.label
        );
    }
    let _ = writeln!(
        f,
        r##"<text x="{:.2}" y="{:.2}" font-family="monospace" font-size="{:.2}" fill="#94a3b8">Ring-2 v3.1: {} Stuecke ({} geschl. Ecken) | A = {} | {} Kanten (0 Dupl.) | Exact i64 Verified</text>"##,
                     min_x - pad * 0.7, min_y - pad * 0.38, base_fs * 0.9, placed.len(), closed, area_a, edges_cnt
    );
    let _ = writeln!(f, "</svg>");
}

struct GlobalBest {
    pieces: usize,
    pieces_closed: usize,
    pieces_area: i64,
    max_closed: usize,
    max_closed_pieces: usize,
}

fn worker_loop(
    tid: usize,
    tab: Arc<Tables>,
    mask_order: Arc<Vec<(u8, usize, usize, usize, usize)>>,
               cfg: ScaleCfg,
               mode: SearchMode,
               best_pieces_atomic: Arc<AtomicUsize>,
               best_closed_atomic: Arc<AtomicUsize>,
               best_mutex: Arc<Mutex<GlobalBest>>,
               cnt_centers: Arc<AtomicU64>,
               cnt_flowers: Arc<AtomicU64>,
               cnt_closed_checks: Arc<AtomicU64>,
               cnt_c2_hits: Arc<AtomicU64>,
               start_time: Instant,
) {
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos() as u64;
    let mut rng = Rng::new(nanos ^ ((tid as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15)));

    let mut u_buf = Vec::with_capacity(64);
    let mut adj: [Vec<Vec<Trans>>; 6] = Default::default();
    let mut rev: [Vec<Vec<Trans>>; 6] = Default::default();
    for i in 0..6 {
        adj[i] = vec![Vec::new(); MAX_EDGE + 1];
        rev[i] = vec![Vec::new(); MAX_EDGE + 1];
    }
    let mut active_x: [Vec<usize>; 6] = Default::default();
    let mut active_y: [Vec<usize>; 6] = Default::default();
    let mut bcache = BridgeCache::new();
    let mut fwd_by_s3: HashMap<i64, Vec<(Trans, Trans, Trans, BitSet, usize, usize)>> = HashMap::new();

    let mut loc_c = 0u64;
    let mut loc_f = 0u64;
    let mut loc_cc = 0u64;
    let mut loc_c2 = 0u64;
    let mut dummy_2ab = 0u64;

    loop {
        let Some((e, area_a, center_bits)) = sample_center(&mut rng, &cfg) else { continue };
        loc_c += 1;
        if (loc_c & 255) == 0 {
            cnt_centers.fetch_add(256, Ordering::Relaxed);
            if loc_f > 0 { cnt_flowers.fetch_add(loc_f, Ordering::Relaxed); loc_f = 0; }
            if loc_cc > 0 { cnt_closed_checks.fetch_add(loc_cc, Ordering::Relaxed); loc_cc = 0; }
            if loc_c2 > 0 { cnt_c2_hits.fetch_add(loc_c2, Ordering::Relaxed); loc_c2 = 0; }
        }

        let s_min = cfg.min_edge;
        let s_max = (((area_a as f64).sqrt() * cfg.r1_s_mult) as i64).min(cfg.r1_s_cap);

        let mut ok_graph = true;
        for i in 0..6 {
            for &x in &active_x[i] { adj[i][x].clear(); }
            active_x[i].clear();
            if i >= 3 {
                for &y in &active_y[i] { rev[i][y].clear(); }
                active_y[i].clear();
            }

            let ei = e[i];
            for x in s_min..=s_max {
                if center_bits.has(x) { continue; }
                if 2 * ei * x >= area_a { break; }
                let m = ei + x;
                let d = 2 * m;
                let c_val = area_a - ei * ei - 2 * ei * x;
                let min_u2 = d * s_min - c_val;
                let max_u2 = d * s_max - c_val;
                if max_u2 < 1 { continue; }
                let mut u_min = if min_u2 > 1 { (min_u2 as f64).sqrt().ceil() as i64 } else { 1 };
                if u_min < s_min { u_min = s_min; }
                let u_max = (m - s_min).min((max_u2 as f64).sqrt().floor() as i64);
                if u_min > u_max { continue; }

                solve_quad_mod(&tab, m, c_val, u_min, u_max, &mut u_buf);
                for &u in &u_buf {
                    let y = (u * u + c_val) / d;
                    if y < s_min || y > s_max || y == x || center_bits.has(y) { continue; }
                    let o1 = x + ei - u;
                    let o2 = y + ei - u;
                    if o1 < s_min || o2 < s_min || o1 > MAX_EDGE as i64 || o2 > MAX_EDGE as i64 || u > MAX_EDGE as i64 { continue; }
                    if u == x || u == y || o1 == x || o1 == y || o1 == u
                        || o2 == x || o2 == y || o2 == u || o2 == o1 { continue; }
                        if center_bits.has(u) || center_bits.has(o1) || center_bits.has(o2) { continue; }

                        let tr = Trans { x, y, u, o1, o2 };
                    let xu = x as usize;
                    if adj[i][xu].is_empty() { active_x[i].push(xu); }
                    adj[i][xu].push(tr);
                    if i >= 3 {
                        let yu = y as usize;
                        if rev[i][yu].is_empty() { active_y[i].push(yu); }
                        rev[i][yu].push(tr);
                    }
                }
            }
            if active_x[i].is_empty() { ok_graph = false; break; }
        }
        if !ok_graph { continue; }

        bcache.clear();
        let cur_best_p = best_pieces_atomic.load(Ordering::Relaxed);
        let cur_best_c = best_closed_atomic.load(Ordering::Relaxed);

        for &s0_u in &active_x[0] {
            if rev[5][s0_u].is_empty() { continue; }
            let s0 = s0_u as i64;
            fwd_by_s3.clear();

            for &t1 in &adj[0][s0_u] {
                let s1_u = t1.y as usize;
                if adj[1][s1_u].is_empty() { continue; }
                let mut b1_bits = center_bits;
                b1_bits.set(s0); b1_bits.set(t1.y); b1_bits.set(t1.u); b1_bits.set(t1.o1); b1_bits.set(t1.o2);

                for &t2 in &adj[1][s1_u] {
                    if b1_bits.has(t2.y) || b1_bits.has(t2.u) || b1_bits.has(t2.o1) || b1_bits.has(t2.o2) { continue; }
                    let s2_u = t2.y as usize;
                    if adj[2][s2_u].is_empty() { continue; }

                    let b1_idx = bcache.get_or_build(&tab, t1.o1, t2.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);
                    if bcache.arena[b1_idx].is_empty() { continue; }

                    let mut b2_bits = b1_bits;
                    b2_bits.set(t2.y); b2_bits.set(t2.u); b2_bits.set(t2.o1); b2_bits.set(t2.o2);

                    for &t3 in &adj[2][s2_u] {
                        if b2_bits.has(t3.y) || b2_bits.has(t3.u) || b2_bits.has(t3.o1) || b2_bits.has(t3.o2) { continue; }

                        let b2_idx = bcache.get_or_build(&tab, t2.o1, t3.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);
                        if bcache.arena[b2_idx].is_empty() { continue; }

                        let mut b3_bits = b2_bits;
                        b3_bits.set(t3.y); b3_bits.set(t3.u); b3_bits.set(t3.o1); b3_bits.set(t3.o2);

                        // In C1 or P1 mode, require closed corner C2 right here!
                        if mode == SearchMode::C1 || mode == SearchMode::P1 {
                            let mut has_c2 = false;
                            let b1s = &bcache.arena[b1_idx];
                            let b2s = &bcache.arena[b2_idx];
                            'c2: for &br1 in b1s {
                                if !b3_bits.disjoint(&br1.bits) { continue; }
                                let u1 = b3_bits.union(&br1.bits);
                                for &br2 in b2s {
                                    if !u1.disjoint(&br2.bits) { continue; }
                                    let u2 = u1.union(&br2.bits);
                                    if check_closed_corner(br1.o2, t2.u, br2.y, area_a, &u2, s_min, &mut loc_cc).is_some() {
                                        has_c2 = true;
                                        loc_c2 += 1;
                                        break 'c2;
                                    }
                                }
                            }
                            if !has_c2 { continue; }
                        }

                        fwd_by_s3.entry(t3.y).or_default().push((t1, t2, t3, b3_bits, b1_idx, b2_idx));
                    }
                }
            }
            if fwd_by_s3.is_empty() { continue; }

            for &t6 in &rev[5][s0_u] {
                let s5_u = t6.x as usize;
                if rev[4][s5_u].is_empty() { continue; }
                let mut r6 = BitSet::default();
                r6.set(t6.x); r6.set(t6.u); r6.set(t6.o1); r6.set(t6.o2);

                for &t5 in &rev[4][s5_u] {
                    if t5.x == s0 || r6.has(t5.x) || r6.has(t5.u) || r6.has(t5.o1) || r6.has(t5.o2) { continue; }
                    let s4_u = t5.x as usize;
                    if rev[3][s4_u].is_empty() { continue; }

                    let b5_idx = bcache.get_or_build(&tab, t5.o1, t6.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);
                    if bcache.arena[b5_idx].is_empty() { continue; }

                    let mut r5 = r6;
                    r5.set(t5.x); r5.set(t5.u); r5.set(t5.o1); r5.set(t5.o2);

                    for &t4 in &rev[3][s4_u] {
                        let s3 = t4.x;
                        let Some(bucket) = fwd_by_s3.get(&s3) else { continue };
                        if r5.has(s3) || r5.has(t4.u) || r5.has(t4.o1) || r5.has(t4.o2) { continue; }

                        let b4_idx = bcache.get_or_build(&tab, t4.o1, t5.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);
                        if bcache.arena[b4_idx].is_empty() { continue; }

                        let mut r4 = r5;
                        r4.set(t4.u); r4.set(t4.o1); r4.set(t4.o2);

                        // Only in strict P1 mode require C5 on backward half too
                        if mode == SearchMode::P1 {
                            let mut has_c5 = false;
                            let r4_full = r4.union(&center_bits);
                            let b4s = &bcache.arena[b4_idx];
                            let b5s = &bcache.arena[b5_idx];
                            'c5: for &br4 in b4s {
                                if !r4_full.disjoint(&br4.bits) { continue; }
                                let u4 = r4_full.union(&br4.bits);
                                for &br5 in b5s {
                                    if !u4.disjoint(&br5.bits) { continue; }
                                    let u5 = u4.union(&br5.bits);
                                    if check_closed_corner(br4.o2, t5.u, br5.y, area_a, &u5, s_min, &mut loc_cc).is_some() {
                                        has_c5 = true;
                                        break 'c5;
                                    }
                                }
                            }
                            if !has_c5 { continue; }
                        }

                        for &(t1, t2, t3, fwd_bits, b1_idx, b2_idx) in bucket {
                            if !fwd_bits.disjoint(&r4) { continue; }
                            let mut base_bits = fwd_bits.union(&r4);
                            base_bits.set(s3);
                            loc_f += 1;

                            let b3_idx = bcache.get_or_build(&tab, t3.o1, t4.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);
                            let b6_idx = bcache.get_or_build(&tab, t6.o1, t1.o2, area_a, &center_bits, s_min, &mut u_buf, &mut dummy_2ab);

                            let b_raw = [
                                bcache.arena[b1_idx].as_slice(),
                                bcache.arena[b2_idx].as_slice(),
                                bcache.arena[b3_idx].as_slice(),
                                bcache.arena[b4_idx].as_slice(),
                                bcache.arena[b5_idx].as_slice(),
                                bcache.arena[b6_idx].as_slice(),
                            ];
                            let spokes = [s0, t1.y, t2.y, s3, t5.x, t6.x];
                            let trs = [t1, t2, t3, t4, t5, t6];

                            if let Some(sol) = evaluate_ring2_graph(
                                &tab, &mask_order, e, area_a, spokes, trs, &base_bits,
                                b_raw, s_min, cur_best_p, cur_best_c, &mut u_buf, &mut loc_cc,
                            ) {
                                let mut guard = best_mutex.lock().unwrap();
                                let new_p = sol.total_pieces > guard.pieces
                                || (sol.total_pieces == guard.pieces && sol.closed_corners > guard.pieces_closed);
                                let new_c = sol.closed_corners > guard.max_closed
                                || (sol.closed_corners == guard.max_closed && sol.total_pieces > guard.max_closed_pieces);

                                if new_p || new_c {
                                    match verify_exact_eisenstein(&sol) {
                                        Ok((placed, edge_cnt)) => {
                                            if new_p {
                                                guard.pieces = sol.total_pieces;
                                                guard.pieces_closed = sol.closed_corners;
                                                guard.pieces_area = sol.area_a;
                                                best_pieces_atomic.store(sol.total_pieces, Ordering::Relaxed);
                                                write_svg_and_cert("best_ring2.svg", "best_ring2_cert.txt", &placed, sol.area_a, sol.closed_corners, edge_cnt);
                                            }
                                            if new_c {
                                                guard.max_closed = sol.closed_corners;
                                                guard.max_closed_pieces = sol.total_pieces;
                                                best_closed_atomic.store(sol.closed_corners, Ordering::Relaxed);
                                                write_svg_and_cert("best_closed_corners.svg", "best_closed_cert.txt", &placed, sol.area_a, sol.closed_corners, edge_cnt);
                                            }

                                            let elapsed = start_time.elapsed().as_secs_f64();
                                            let c_tot = cnt_centers.load(Ordering::Relaxed);
                                            let f_tot = cnt_flowers.load(Ordering::Relaxed);
                                            let base_name = format!("ring2_{}pieces_{}closed_A{}", sol.total_pieces, sol.closed_corners, sol.area_a);
                                            write_svg_and_cert(&format!("{}.svg", base_name), &format!("{}.txt", base_name), &placed, sol.area_a, sol.closed_corners, edge_cnt);

                                            let tag = if new_p && new_c { "STUECK- & ECKEN-REKORD" } else if new_p { "STUECK-REKORD" } else { "GESCHL.-ECKEN-REKORD" };
                                            println!("\n========================================================================");
                                            println!("[{} @ {:.2}s] {} Stuecke | {} geschl. 3-Nachbar-Ecken | A = {} (mod4={})",
                                                     tag, elapsed, sol.total_pieces, sol.closed_corners, sol.area_a, sol.area_a & 3);
                                            println!("  EXACT i64 VERIFIED: {} geom. Kanten (0 Duplikate, 0 Ueberlappung, exakt 120 deg)", edge_cnt);
                                            println!("  Durchsatz: {} Zentren ({:.0}/s) | {} Blumen ({:.0}/s)",
                                                     c_tot, c_tot as f64 / elapsed.max(0.001), f_tot, f_tot as f64 / elapsed.max(0.001));
                                            println!("  Gespeichert: {}.svg & {}.txt", base_name, base_name);
                                            for h in &placed {
                                                println!("    {:>2} ({:>2},{:>2}) [{:<13}]: T={:<4} TR={:<4} BR={:<4} B={:<4} BL={:<4} TL={:<4}",
                                                         h.label, h.q, h.r, h.kind, h.l[0], h.l[1], h.l[2], h.l[3], h.l[4], h.l[5]);
                                            }
                                            println!("========================================================================\n");
                                        }
                                        Err(VerifyErr::Overlap) => {}
                                        Err(VerifyErr::Fatal(msg)) => eprintln!("[BUG] Exact verifier failed: {}", msg),
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(16);
    let mut scale = String::from("small");
    let mut mode = SearchMode::C1;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { if i + 1 < args.len() { threads = args[i + 1].parse().unwrap_or(threads); i += 1; } }
            "--scale" => { if i + 1 < args.len() { scale = args[i + 1].clone(); i += 1; } }
            "--mode" => {
                if i + 1 < args.len() {
                    mode = match args[i + 1].as_str() {
                        "p1" => SearchMode::P1,
                        "p2" => SearchMode::P2,
                        _ => SearchMode::C1,
                    };
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let cfg = match scale.as_str() {
        "tiny"   => ScaleCfg { base_min: 14, base_max: 36, max_k: 10, min_edge: 1, r1_s_mult: 1.55, r1_s_cap: 180 },
        "small"  => ScaleCfg { base_min: 20, base_max: 54, max_k: 14, min_edge: 2, r1_s_mult: 1.55, r1_s_cap: 260 },
        "large"  => ScaleCfg { base_min: 55, base_max: 130, max_k: 26, min_edge: 5, r1_s_mult: 1.55, r1_s_cap: 480 },
        _        => ScaleCfg { base_min: 32, base_max: 80, max_k: 18, min_edge: 3, r1_s_mult: 1.55, r1_s_cap: 360 },
    };

    let t0 = Instant::now();
    let tab = Arc::new(Tables::build());
    self_test_tables(&tab);
    let mask_order = Arc::new(build_mask_order());

    let mode_str = match mode {
        SearchMode::P2 => "p2 (B1+B2+B4+B5)",
        SearchMode::C1 => "c1 (C2 geschl. erzwungen -> jagt 1..6 geschl. Ecken!)",
        SearchMode::P1 => "p1 (C2+C5 geschl. erzwungen)",
    };
    println!("Tabellen & CRT-Selbsttest OK in {:.2} ms ({:.2} MB).",
             t0.elapsed().as_secs_f64() * 1000.0, (tab.sqrt_flat.len() * 2) as f64 / 1_048_576.0);
    println!("Starte ring2_hunter_v3.1 | mode={} | scale={} | threads={}\n", mode_str, scale, threads);

    let best_pieces_atomic = Arc::new(AtomicUsize::new(7));
    let best_closed_atomic = Arc::new(AtomicUsize::new(0));
    let best_mutex = Arc::new(Mutex::new(GlobalBest {
        pieces: 0, pieces_closed: 0, pieces_area: i64::MAX,
        max_closed: 0, max_closed_pieces: 0,
    }));
    let cnt_centers = Arc::new(AtomicU64::new(0));
    let cnt_flowers = Arc::new(AtomicU64::new(0));
    let cnt_closed_checks = Arc::new(AtomicU64::new(0));
    let cnt_c2_hits = Arc::new(AtomicU64::new(0));
    let start_time = Instant::now();

    for tid in 0..threads {
        let (tc, mc, bp, bc, bm, cc, cf, ccc, c2) = (
            Arc::clone(&tab), Arc::clone(&mask_order),
                                                     Arc::clone(&best_pieces_atomic), Arc::clone(&best_closed_atomic),
                                                     Arc::clone(&best_mutex), Arc::clone(&cnt_centers),
                                                     Arc::clone(&cnt_flowers), Arc::clone(&cnt_closed_checks), Arc::clone(&cnt_c2_hits),
        );
        thread::spawn(move || {
            worker_loop(tid, tc, mc, cfg, mode, bp, bc, bm, cc, cf, ccc, c2, start_time);
        });
    }

    loop {
        thread::sleep(std::time::Duration::from_secs(5));
        let el = start_time.elapsed().as_secs_f64();
        let c = cnt_centers.load(Ordering::Relaxed);
        let f = cnt_flowers.load(Ordering::Relaxed);
        let cc = cnt_closed_checks.load(Ordering::Relaxed);
        let c2 = cnt_c2_hits.load(Ordering::Relaxed);
        let g = best_mutex.lock().unwrap();
        println!(
            "[Status {:>6.1}s] Rekord: {} St. ({} geschl., A={}) | Max-Ecken: {} ({} St.) | Zentren: {:.0}/s | C2-Treffer: {:.0}/s | Blumen: {:.1}/s | Geom-Ecken-Checks: {:.0}/s",
                 el, g.pieces, g.pieces_closed,
                 if g.pieces_area == i64::MAX { 0 } else { g.pieces_area },
                     g.max_closed, g.max_closed_pieces,
                 c as f64 / el, c2 as f64 / el, f as f64 / el, cc as f64 / el
        );
    }
}
