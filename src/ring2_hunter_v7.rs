// ring2_hunter_v7.rs
// v6b (fwd/rev bitsets) + 207x lower-RAM 1x-center-hash Multi-Blume Join
// + 12M SPF sieve (fast up to A ~ 4.5M) + built-in cap-free i64 expansion on closed>=2 seeds
// + super_top (65|A or 85|A or 25|A, 3,7,11 ∤ A) + --a-file + Exact i64 Eisenstein Verification
// + super221 (13*17 | A, 3,5,7,11 ∤ A): Gaussian-rich class without the factor 5
//
// Compile (0 warnings):
//   rustc -O -C target-cpu=native -C lto=fat -C codegen-units=1 ring2_hunter_v7.rs -o ring2_hunter_v7
//
// Run (hunting 17-19 pieces & 3+ closed corners):
//   ./ring2_hunter_v7 --start 200000 --end 4500000 --filter super_top --rel-edge 1.45 | tee v7_super_top.log

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const SPF_MAX: usize = 12_000_000;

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

type Hex = [u16; 6];
type Hex64 = [i64; 6];

#[inline(always)]
fn to_h64(h: Hex) -> Hex64 {
    [h[0] as i64, h[1] as i64, h[2] as i64, h[3] as i64, h[4] as i64, h[5] as i64]
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CatEntry {
    e: u16,
    x: u16,
    y: u16,
    u: u16,
    o1: u16,
    o2: u16,
}

#[derive(Clone)]
struct Flower {
    c: Hex,
    p: [Hex; 6],
}

#[derive(Clone, Copy)]
struct Mate {
    b_left: Hex,
    corner: Hex,
    b_right: Hex,
    new_e: [u16; 11],
}

#[derive(Clone, Copy)]
struct OpenCand64 {
    h: Hex64,
    new_edges: [i64; 5],
    n_new: usize,
}

#[derive(Clone)]
struct Ring2Record {
    area_a: i64,
    c: Hex64,
    p: [Hex64; 6],
    bridges: [Option<Hex64>; 6],
    corners: [Option<(Hex64, bool)>; 6],
    total_pieces: usize,
    closed_corners: usize,
    overlapping_flowers: usize,
}

#[inline(always)]
fn hash_hex(h: Hex) -> u64 {
    let mut x = (h[0] as u64)
        | ((h[1] as u64) << 16)
        | ((h[2] as u64) << 32)
        | ((h[3] as u64) << 48);
    let y = (h[4] as u64) | ((h[5] as u64) << 16);
    x ^= y.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

// Returns (canonical_hex, rot_back, flip_back) such that orient_hex(canonical_hex, rot_back, flip_back) == h
#[inline(always)]
fn canonicalize_hex(h: Hex) -> (Hex, usize, bool) {
    let mut mp = 0usize;
    let mut mv = h[0];
    for i in 1..6 {
        if h[i] < mv {
            mv = h[i];
            mp = i;
        }
    }
    let rot_back = (6 - mp) % 6;
    if h[(mp + 1) % 6] < h[(mp + 5) % 6] {
        let mut c = [0u16; 6];
        for i in 0..6 { c[i] = h[(i + mp) % 6]; }
        (c, rot_back, false)
    } else {
        let mut c = [0u16; 6];
        for i in 0..6 { c[i] = h[(mp + 6 - i) % 6]; }
        (c, rot_back, true)
    }
}

#[inline(always)]
fn orient_petal(f: &Flower, rot: usize, flip: bool, k: usize) -> Hex {
    let mut out = [0u16; 6];
    if !flip {
        let src = &f.p[(k + rot) % 6];
        for i in 0..6 { out[i] = src[(i + rot) % 6]; }
    } else {
        let k2 = (k + rot) % 6;
        let src = &f.p[(6 - k2) % 6];
        for i in 0..6 {
            let i2 = (i + rot) % 6;
            out[i] = src[(6 - i2) % 6];
        }
    }
    out
}

#[inline(always)]
fn orient_center(c_in: Hex, rot: usize, flip: bool) -> Hex {
    let mut out = [0u16; 6];
    if !flip {
        for i in 0..6 { out[i] = c_in[(i + rot) % 6]; }
    } else {
        for i in 0..6 {
            let i2 = (i + rot) % 6;
            out[i] = c_in[(6 - i2) % 6];
        }
    }
    out
}

struct SpfTable {
    spf: Vec<u32>,
}

impl SpfTable {
    fn build() -> Self {
        let mut spf = vec![0u32; SPF_MAX + 1];
        for i in 2..=SPF_MAX {
            if spf[i] == 0 {
                spf[i] = i as u32;
                if i <= SPF_MAX / i {
                    let mut j = i * i;
                    while j <= SPF_MAX {
                        if spf[j] == 0 { spf[j] = i as u32; }
                        j += i;
                    }
                }
            }
        }
        SpfTable { spf }
    }

    #[inline]
    fn divisors(&self, mut n: i64, divs: &mut Vec<i64>) {
        divs.clear();
        divs.push(1);
        let mut factors: [(i64, u32); 16] = [(0, 0); 16];
        let mut nf = 0usize;

        if n > SPF_MAX as i64 {
            let mut d = 2i64;
            while d * d <= n && n > SPF_MAX as i64 {
                if n % d == 0 {
                    let mut k = 0u32;
                    while n % d == 0 { n /= d; k += 1; }
                    factors[nf] = (d, k);
                    nf += 1;
                }
                d += if d == 2 { 1 } else { 2 };
            }
            if n > SPF_MAX as i64 {
                factors[nf] = (n, 1);
                nf += 1;
                n = 1;
            }
        }

        let mut nu = n as usize;
        while nu > 1 {
            let p = self.spf[nu] as usize;
            let mut k = 0u32;
            while nu % p == 0 { nu /= p; k += 1; }
            factors[nf] = (p as i64, k);
            nf += 1;
        }

        for i in 0..nf {
            let (p, k) = factors[i];
            let cur_len = divs.len();
            let mut pk = 1i64;
            for _ in 0..k {
                pk *= p;
                for j in 0..cur_len {
                    divs.push(divs[j] * pk);
                }
            }
        }
    }
}

#[inline(always)]
fn range_ex(ent: &[CatEntry], off_e: &[u32], e: u16, x: u16) -> (usize, usize) {
    let lo_e = off_e[e as usize] as usize;
    let hi_e = off_e[e as usize + 1] as usize;
    if lo_e == hi_e { return (lo_e, lo_e); }
    let slice = &ent[lo_e..hi_e];
    let rel_lo = slice.partition_point(|en| en.x < x);
    let mut rel_hi = rel_lo;
    while rel_hi < slice.len() && slice[rel_hi].x == x {
        rel_hi += 1;
    }
    (lo_e + rel_lo, lo_e + rel_hi)
}

#[derive(Clone, Copy)]
enum EdgeCap {
    Exhaustive,
    Fixed(i64),
    Relative(f64),
}

fn build_catalog(
    spf: &SpfTable,
    area_a: i64,
    mn: i64,
    cap: EdgeCap,
    divs: &mut Vec<i64>,
    ent: &mut Vec<CatEntry>,
    off_e: &mut Vec<u32>,
) -> usize {
    ent.clear();
    let exact_umax = (area_a + 1 - 2 * mn * (mn + 1)) / (4 * mn + 4);
    let mx = match cap {
        EdgeCap::Exhaustive => exact_umax,
        EdgeCap::Fixed(m) => m.min(exact_umax),
        EdgeCap::Relative(mult) => (((area_a as f64).sqrt() * mult).round() as i64).min(exact_umax),
    }
    .min(u16::MAX as i64 - 1);

    if mx < mn + 5 || 6 * mx * mx < area_a {
        off_e.clear();
        off_e.resize(2, 0);
        return 1;
    }

    let c_const = 2 * mn * (mn + 1);
    let c_lin = 4 * mn + 2;

    for u in (mn + 1)..=mx {
        let lb_sq = u * u + c_lin * u + c_const - area_a;
        let mut e_min = mn;
        if lb_sq > mn * mn {
            let mut r = (lb_sq as f64).sqrt().ceil() as i64;
            while (r - 1) * (r - 1) >= lb_sq && r > mn { r -= 1; }
            while r * r < lb_sq { r += 1; }
            if r > e_min { e_min = r; }
        }
        if e_min >= u { continue; }

        let u2 = u * u;
        for e in e_min..u {
            let sum = area_a + e * e + u2;
            if (sum & 1) != 0 { continue; }
            let n = sum >> 1;
            let p_min = (e + mn).max(u + mn);
            let p_max = e + mx;
            if p_min * p_min >= n { continue; }

            spf.divisors(n, divs);
            for &p in divs.iter() {
                if p * p >= n { continue; }
                if p < p_min || p > p_max { continue; }
                let q = n / p;
                if q < p_min || q > p_max { continue; }

                let y = p - e;
                let x = q - e;
                let o1 = x + e - u;
                let o2 = y + e - u;
                if o1 < mn || o2 < mn || o1 > mx || o2 > mx { continue; }
                if x == y || x == e || x == u || y == e || y == u
                    || o1 == e || o1 == u || o1 == x || o1 == y
                    || o2 == e || o2 == u || o2 == x || o2 == y || o2 == o1 {
                    continue;
                }

                let (eu, xu, yu, uu, o1u, o2u) = (e as u16, x as u16, y as u16, u as u16, o1 as u16, o2 as u16);
                ent.push(CatEntry { e: eu, x: xu, y: yu, u: uu, o1: o1u, o2: o2u });
                ent.push(CatEntry { e: uu, x: o1u, y: o2u, u: eu, o1: xu, o2: yu });
                ent.push(CatEntry { e: eu, x: yu, y: xu, u: uu, o1: o2u, o2: o1u });
                ent.push(CatEntry { e: uu, x: o2u, y: o1u, u: eu, o1: yu, o2: xu });
            }
        }
    }

    ent.sort_unstable();
    let w = (mx + 1) as usize;
    off_e.clear();
    off_e.resize(w + 1, 0);
    for en in ent.iter() {
        off_e[en.e as usize + 1] += 1;
    }
    for i in 1..=w {
        off_e[i] += off_e[i - 1];
    }
    w
}

#[allow(clippy::too_many_arguments)]
fn enum_petals(
    i: usize,
    s0: u16,
    si: u16,
    c: &Hex,
    p: &mut [Hex; 6],
    used: &mut [bool],
    ent: &[CatEntry],
    off_e: &[u32],
    fwd: &[u64],
    rev: &[u64],
    w: usize,
    out: &mut Vec<Flower>,
) {
    let (lo, hi) = if i == 0 {
        (off_e[c[0] as usize] as usize, off_e[c[0] as usize + 1] as usize)
    } else {
        range_ex(ent, off_e, c[i], si)
    };

    for idx in lo..hi {
        let en = ent[idx];
        let x = en.x;
        let s0n = if i == 0 { x } else { s0 };
        if i == 0 {
            if used[x as usize] { continue; }
            let k = c[5] as usize * w + x as usize;
            if ((rev[k >> 6] >> (k & 63)) & 1) == 0 { continue; }
        }
        let last = i == 5;
        if last {
            if en.y != s0n { continue; }
        } else {
            if used[en.y as usize] { continue; }
            let k = c[i + 1] as usize * w + en.y as usize;
            if ((fwd[k >> 6] >> (k & 63)) & 1) == 0 { continue; }
        }
        if used[en.u as usize] || used[en.o1 as usize] || used[en.o2 as usize] { continue; }

        let mut h = [0u16; 6];
        h[(i + 3) % 6] = c[i];
        h[(i + 4) % 6] = x;
        h[(i + 2) % 6] = en.y;
        h[i] = en.u;
        h[(i + 1) % 6] = en.o1;
        h[(i + 5) % 6] = en.o2;
        p[i] = h;

        if last {
            out.push(Flower { c: *c, p: *p });
            continue;
        }

        if i == 0 { used[x as usize] = true; }
        used[en.y as usize] = true;
        used[en.u as usize] = true;
        used[en.o1 as usize] = true;
        used[en.o2 as usize] = true;

        enum_petals(i + 1, s0n, en.y, c, p, used, ent, off_e, fwd, rev, w, out);

        if i == 0 { used[x as usize] = false; }
        used[en.y as usize] = false;
        used[en.u as usize] = false;
        used[en.o1 as usize] = false;
        used[en.o2 as usize] = false;
    }
}

fn find_all_canonical_flowers(
    ent: &[CatEntry],
    off_e: &[u32],
    w: usize,
    used: &mut Vec<bool>,
    fwd: &mut Vec<u64>,
    rev: &mut Vec<u64>,
    out: &mut Vec<Flower>,
) {
    out.clear();
    used.clear();
    used.resize(w, false);

    let nb = (w * w + 63) / 64;
    fwd.clear(); fwd.resize(nb, 0);
    rev.clear(); rev.resize(nb, 0);
    for en in ent.iter() {
        let k1 = en.e as usize * w + en.x as usize; fwd[k1 >> 6] |= 1u64 << (k1 & 63);
        let k2 = en.e as usize * w + en.y as usize; rev[k2 >> 6] |= 1u64 << (k2 & 63);
    }

    let mut p = [[0u16; 6]; 6];
    for en in ent.iter() {
        let e = en.e;
        if en.x >= en.y { continue; }
        if e >= en.x || e >= en.o2 || e >= en.u || e >= en.o1 || e >= en.y { continue; }
        let c: Hex = [e, en.x, en.o2, en.u, en.o1, en.y];
        // Quick check: every edge of c must appear at least once in catalog
        if (0..6).any(|k| off_e[c[k] as usize] == off_e[c[k] as usize + 1]) { continue; }
        for &z in &c { used[z as usize] = true; }
        enum_petals(0, 0, 0, &c, &mut p, used, ent, off_e, fwd, rev, w, out);
        for &z in &c { used[z as usize] = false; }
    }
}

// --- Cap-free (UNLIMITED max_edge!) exact i64 Case-2 solvers for closed_corners >= 2 seeds ---
fn solve_bridge_capfree(area_a: i64, bi: usize, h_i: Hex64, h_next: Hex64, used_set: &HashSet<i64>, out: &mut Vec<Hex64>) {
    out.clear();
    let e = h_next[bi];
    let x = h_i[(bi + 1) % 6];
    if 2 * e * x >= area_a { return; }
    let m = e + x;
    let d = 2 * m;
    let c_val = area_a - e * e - 2 * e * x;
    let mut u = 1i64;
    if ((u * u + c_val) & 1) != 0 { u += 1; }
    while u < m {
        let num = u * u + c_val;
        if num > 0 && num % d == 0 {
            let y = num / d;
            let o1 = x + e - u;
            let o2 = y + e - u;
            if y >= 1 && o1 >= 1 && o2 >= 1
                && y != u && o1 != u && o1 != y && o2 != u && o2 != y && o2 != o1
                && !used_set.contains(&y) && !used_set.contains(&u) && !used_set.contains(&o1) && !used_set.contains(&o2)
            {
                let mut h = [0i64; 6];
                h[(bi + 3) % 6] = e;
                h[(bi + 4) % 6] = x;
                h[(bi + 2) % 6] = y;
                h[bi] = u;
                h[(bi + 1) % 6] = o1;
                h[(bi + 5) % 6] = o2;
                out.push(h);
            }
        }
        u += 2;
    }
}

fn solve_open_or_iso_capfree(
    area_a: i64,
    ci: usize,
    h_ci: Hex64,
    b_left: Option<Hex64>,
    b_right: Option<Hex64>,
    used_set: &HashSet<i64>,
    ent: &[CatEntry],
    off_e: &[u32],
    iso_limit: usize,
    out: &mut Vec<OpenCand64>,
) {
    out.clear();
    let e_mid = h_ci[ci];
    match (b_left, b_right) {
        (Some(bl), None) => {
            let x = bl[(ci + 1) % 6];
            if 2 * e_mid * x >= area_a { return; }
            let m = e_mid + x;
            let d = 2 * m;
            let c_val = area_a - e_mid * e_mid - 2 * e_mid * x;
            let mut u = 1i64;
            if ((u * u + c_val) & 1) != 0 { u += 1; }
            while u < m {
                let num = u * u + c_val;
                if num > 0 && num % d == 0 {
                    let y = num / d;
                    let o1 = x + e_mid - u;
                    let o2 = y + e_mid - u;
                    if y >= 1 && o1 >= 1 && o2 >= 1
                        && y != u && o1 != u && o1 != y && o2 != u && o2 != y && o2 != o1
                        && !used_set.contains(&y) && !used_set.contains(&u) && !used_set.contains(&o1) && !used_set.contains(&o2)
                    {
                        let mut h = [0i64; 6];
                        h[(ci + 3) % 6] = e_mid; h[(ci + 4) % 6] = x; h[(ci + 2) % 6] = y;
                        h[ci] = u; h[(ci + 1) % 6] = o1; h[(ci + 5) % 6] = o2;
                        out.push(OpenCand64 { h, new_edges: [y, u, o1, o2, 0], n_new: 4 });
                    }
                }
                u += 2;
            }
        }
        (None, Some(br)) => {
            let y = br[(ci + 5) % 6];
            if 2 * e_mid * y >= area_a { return; }
            let m = e_mid + y;
            let d = 2 * m;
            let c_val = area_a - e_mid * e_mid - 2 * e_mid * y;
            let mut u = 1i64;
            if ((u * u + c_val) & 1) != 0 { u += 1; }
            while u < m {
                let num = u * u + c_val;
                if num > 0 && num % d == 0 {
                    let x = num / d;
                    let o2 = y + e_mid - u;
                    let o1 = x + e_mid - u;
                    if x >= 1 && o1 >= 1 && o2 >= 1
                        && x != u && o1 != u && o1 != x && o2 != u && o2 != x && o2 != o1
                        && !used_set.contains(&x) && !used_set.contains(&u) && !used_set.contains(&o1) && !used_set.contains(&o2)
                    {
                        let mut h = [0i64; 6];
                        h[(ci + 3) % 6] = e_mid; h[(ci + 4) % 6] = x; h[(ci + 2) % 6] = y;
                        h[ci] = u; h[(ci + 1) % 6] = o1; h[(ci + 5) % 6] = o2;
                        out.push(OpenCand64 { h, new_edges: [x, u, o1, o2, 0], n_new: 4 });
                    }
                }
                u += 2;
            }
        }
        (None, None) => {
            if (e_mid as usize) + 1 < off_e.len() {
                let lo = off_e[e_mid as usize] as usize;
                let hi = off_e[e_mid as usize + 1] as usize;
                for idx in lo..hi {
                    let en = ent[idx];
                    let (x, y, u, o1, o2) = (en.x as i64, en.y as i64, en.u as i64, en.o1 as i64, en.o2 as i64);
                    if used_set.contains(&x) || used_set.contains(&y) || used_set.contains(&u)
                        || used_set.contains(&o1) || used_set.contains(&o2) {
                        continue;
                    }
                    let mut h = [0i64; 6];
                    h[(ci + 3) % 6] = e_mid; h[(ci + 4) % 6] = x; h[(ci + 2) % 6] = y;
                    h[ci] = u; h[(ci + 1) % 6] = o1; h[(ci + 5) % 6] = o2;
                    out.push(OpenCand64 { h, new_edges: [x, y, u, o1, o2], n_new: 5 });
                    if out.len() >= iso_limit { break; }
                }
            }
        }
        _ => {}
    }
}

fn dfs_open_capfree(
    slots: &[usize],
    pos: usize,
    cands: &[Vec<OpenCand64>; 6],
    used_set: &mut HashSet<i64>,
    cur: &mut [Option<(Hex64, bool)>; 6],
    placed: usize,
    best_cnt: &mut usize,
    best_cur: &mut [Option<(Hex64, bool)>; 6],
) {
    if placed + (slots.len() - pos) <= *best_cnt { return; }
    if pos == slots.len() {
        if placed > *best_cnt {
            *best_cnt = placed;
            *best_cur = *cur;
        }
        return;
    }
    let ci = slots[pos];
    for cand in &cands[ci] {
        let mut ok = true;
        for k in 0..cand.n_new {
            if used_set.contains(&cand.new_edges[k]) { ok = false; break; }
        }
        if !ok { continue; }
        for k in 0..cand.n_new { used_set.insert(cand.new_edges[k]); }
        cur[ci] = Some((cand.h, false));
        dfs_open_capfree(slots, pos + 1, cands, used_set, cur, placed + 1, best_cnt, best_cur);
        cur[ci] = None;
        for k in 0..cand.n_new { used_set.remove(&cand.new_edges[k]); }
        if *best_cnt == slots.len() { return; }
    }
    dfs_open_capfree(slots, pos + 1, cands, used_set, cur, placed, best_cnt, best_cur);
}

#[allow(clippy::too_many_arguments)]
fn expand_seed_capfree(
    area_a: i64,
    f0: &Flower,
    b_seed_u16: [Option<Hex>; 6],
    c_seed_u16: [Option<(Hex, bool)>; 6],
    closed_cnt: usize,
    ent: &[CatEntry],
    off_e: &[u32],
) -> Ring2Record {
    let c64 = to_h64(f0.c);
    let mut p64 = [[0i64; 6]; 6];
    for k in 0..6 { p64[k] = to_h64(f0.p[k]); }
    let mut b_seed = [None; 6];
    let mut c_seed = [None; 6];
    let mut used_set: HashSet<i64> = HashSet::with_capacity(96);
    for &v in &c64 { used_set.insert(v); }
    for k in 0..6 { for &v in &p64[k] { used_set.insert(v); } }
    for k in 0..6 {
        if let Some(bh) = b_seed_u16[k] {
            let b64 = to_h64(bh);
            for &v in &b64 { used_set.insert(v); }
            b_seed[k] = Some(b64);
        }
        if let Some((ch, fl)) = c_seed_u16[k] {
            let ch64 = to_h64(ch);
            for &v in &ch64 { used_set.insert(v); }
            c_seed[k] = Some((ch64, fl));
        }
    }

    let mut b_cands: [Vec<Hex64>; 6] = Default::default();
    let mut o_cands: [Vec<OpenCand64>; 6] = Default::default();
    let mut seed_mask = 0u8;
    let mut empty_b = [0usize; 6];
    let mut n_empty = 0usize;

    for bi in 0..6 {
        if b_seed[bi].is_some() {
            seed_mask |= 1 << bi;
        } else {
            solve_bridge_capfree(area_a, bi, p64[bi], p64[(bi + 1) % 6], &used_set, &mut b_cands[bi]);
            if !b_cands[bi].is_empty() {
                empty_b[n_empty] = bi;
                n_empty += 1;
            }
        }
    }

    let mut subsets: Vec<(u8, usize)> = Vec::with_capacity(1 << n_empty);
    for sub in 0u8..(1u8 << n_empty) {
        let mut full_mask = seed_mask;
        for bit in 0..n_empty {
            if (sub & (1 << bit)) != 0 { full_mask |= 1 << empty_b[bit]; }
        }
        let b_tot = full_mask.count_ones() as usize;
        let mut open_or_iso = 0usize;
        for ci in 0..6 {
            if c_seed[ci].is_some() { continue; }
            let l = ((full_mask >> ((ci + 5) % 6)) & 1) != 0;
            let r = ((full_mask >> ci) & 1) != 0;
            if !(l && r) { open_or_iso += 1; }
        }
        subsets.push((sub, 7 + b_tot + closed_cnt + open_or_iso));
    }
    subsets.sort_by(|a, b| b.1.cmp(&a.1));

    let base_b_cnt = seed_mask.count_ones() as usize;
    let mut best_rec = Ring2Record {
        area_a, c: c64, p: p64, bridges: b_seed, corners: c_seed,
        total_pieces: 7 + base_b_cnt + closed_cnt,
        closed_corners: closed_cnt,
        overlapping_flowers: 1 + closed_cnt,
    };

    struct ExpCtx<'a> {
        area_a: i64,
        c64: Hex64,
        p64: [Hex64; 6],
        c_seed: [Option<(Hex64, bool)>; 6],
        closed_cnt: usize,
        ent: &'a [CatEntry],
        off_e: &'a [u32],
        b_cands: &'a [Vec<Hex64>; 6],
        o_cands: &'a mut [Vec<OpenCand64>; 6],
        best_rec: &'a mut Ring2Record,
        combos: usize,
        max_combos: usize,
    }

    fn dfs_b(
        ctx: &mut ExpCtx,
        extra: &[usize],
        pos: usize,
        cur_b: &mut [Option<Hex64>; 6],
        used_set: &mut HashSet<i64>,
        b_tot: usize,
        max_p: usize,
    ) {
        if ctx.best_rec.total_pieces >= max_p || ctx.combos >= ctx.max_combos { return; }
        if pos == extra.len() {
            ctx.combos += 1;
            let mut open_slots = [0usize; 6];
            let mut n_open = 0usize;
            for ci in 0..6 {
                if ctx.c_seed[ci].is_some() { continue; }
                let bl = cur_b[(ci + 5) % 6];
                let br = cur_b[ci];
                if bl.is_some() && br.is_some() { continue; }
                solve_open_or_iso_capfree(ctx.area_a, ci, ctx.p64[ci], bl, br, used_set, ctx.ent, ctx.off_e, 48, &mut ctx.o_cands[ci]);
                if !ctx.o_cands[ci].is_empty() {
                    open_slots[n_open] = ci;
                    n_open += 1;
                }
            }
            if 7 + b_tot + ctx.closed_cnt + n_open <= ctx.best_rec.total_pieces { return; }
            let mut best_open = 0usize;
            let mut best_c = ctx.c_seed;
            if n_open > 0 {
                let mut tmp_c = ctx.c_seed;
                dfs_open_capfree(&open_slots[..n_open], 0, ctx.o_cands, used_set, &mut tmp_c, 0, &mut best_open, &mut best_c);
            }
            let total = 7 + b_tot + ctx.closed_cnt + best_open;
            if total > ctx.best_rec.total_pieces {
                *ctx.best_rec = Ring2Record {
                    area_a: ctx.area_a, c: ctx.c64, p: ctx.p64,
                    bridges: *cur_b, corners: best_c,
                    total_pieces: total,
                    closed_corners: ctx.closed_cnt,
                    overlapping_flowers: 1 + ctx.closed_cnt,
                };
            }
            return;
        }

        let bi = extra[pos];
        let s1 = (bi + 3) % 6;
        let s2 = (bi + 4) % 6;
        for &bh in &ctx.b_cands[bi] {
            let mut new_e = [0i64; 4];
            let mut nn = 0usize;
            let mut ok = true;
            for d in 0..6 {
                if d == s1 || d == s2 { continue; }
                let v = bh[d];
                if used_set.contains(&v) { ok = false; break; }
                new_e[nn] = v; nn += 1;
            }
            if !ok { continue; }
            for k in 0..nn { used_set.insert(new_e[k]); }
            cur_b[bi] = Some(bh);
            dfs_b(ctx, extra, pos + 1, cur_b, used_set, b_tot + 1, max_p);
            cur_b[bi] = None;
            for k in 0..nn { used_set.remove(&new_e[k]); }
            if ctx.best_rec.total_pieces >= max_p || ctx.combos >= ctx.max_combos { return; }
        }
    }

    let mut ctx = ExpCtx {
        area_a, c64, p64, c_seed, closed_cnt, ent, off_e,
        b_cands: &b_cands, o_cands: &mut o_cands,
        best_rec: &mut best_rec, combos: 0,
        max_combos: if closed_cnt >= 2 { 1024 } else { 128 },
    };

    for (sub, max_p) in subsets {
        if max_p <= ctx.best_rec.total_pieces { break; }
        let mut extra = [0usize; 6];
        let mut ne = 0usize;
        for bit in 0..n_empty {
            if (sub & (1 << bit)) != 0 { extra[ne] = empty_b[bit]; ne += 1; }
        }
        ctx.combos = 0;
        let mut cur_b = b_seed;
        dfs_b(&mut ctx, &extra[..ne], 0, &mut cur_b, &mut used_set, base_b_cnt, max_p);
    }

    best_rec
}

// --- Exact i64 Eisenstein Verifier + SVG + Certificate ---
struct ExactHex {
    label: String,
    kind: &'static str,
    q: i32,
    r: i32,
    l: Hex64,
    verts: [(i64, i64); 6],
}

enum VerifyErr { Overlap, Fatal(String) }

fn verify_exact_eisenstein(rec: &Ring2Record) -> Result<(Vec<ExactHex>, usize), VerifyErr> {
    let rel_verts = |l: &Hex64| -> Result<[(i64, i64); 6], VerifyErr> {
        let mut v = [(0i64, 0i64); 6];
        let mut cur = (0i64, 0i64);
        for i in 0..6 {
            v[i] = cur;
            cur = (cur.0 + l[i] * EISEN_DIRS[i].0, cur.1 + l[i] * EISEN_DIRS[i].1);
        }
        if cur != (0, 0) { return Err(VerifyErr::Fatal(format!("Closure err {:?}", cur))); }
        Ok(v)
    };

    let mut defs: Vec<(String, &'static str, i32, i32, Hex64)> = Vec::new();
    defs.push(("H0".into(), "center", 0, 0, rec.c));
    for i in 0..6 {
        defs.push((format!("H{}", i + 1), "ring1", DIRS[i].0, DIRS[i].1, rec.p[i]));
    }
    for i in 0..6 {
        if let Some(b) = rec.bridges[i] {
            defs.push((format!("B{}", i + 1), "bridge", DIRS[i].0 + DIRS[(i + 1) % 6].0, DIRS[i].1 + DIRS[(i + 1) % 6].1, b));
        }
    }
    for i in 0..6 {
        if let Some((c, closed)) = rec.corners[i] {
            let kind = if closed {
                "closed_corner"
            } else if rec.bridges[(i + 5) % 6].is_some() || rec.bridges[i].is_some() {
                "open_corner"
            } else {
                "iso_corner"
            };
            defs.push((format!("C{}", i + 1), kind, 2 * DIRS[i].0, 2 * DIRS[i].1, c));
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
                    if nb.l[opp] != l[d] {
                        return Err(VerifyErr::Fatal(format!("edge mismatch {} dir {} ({}) vs {} ({})", label, d, l[d], nb.label, nb.l[opp])));
                    }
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
        if shoelace.abs() != rec.area_a {
            return Err(VerifyErr::Fatal(format!("shoelace {} != {}", shoelace.abs(), rec.area_a)));
        }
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

fn write_svg_and_cert(svg_name: &str, cert_name: &str, placed: &[ExactHex], area_a: i64, closed: usize, flowers_ov: usize, edges_cnt: usize) {
    if let Ok(mut cf) = File::create(cert_name) {
        let _ = writeln!(cf, "# EIH-EA-U Exact Eisenstein Solution Certificate (v7 Ultra-Low-RAM + Cap-Free)");
        let _ = writeln!(cf, "pieces={} closed_corners={} overlapping_flowers={} unique_edges={} area_A={}",
            placed.len(), closed, flowers_ov, edges_cnt, area_a);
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
            "open_corner" => "#fb923c",
            _ => "#f472b6",
        };
        let opacity = if h.kind == "closed_corner" { "0.58" } else { "0.32" };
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
        r##"<text x="{:.2}" y="{:.2}" font-family="monospace" font-size="{:.2}" fill="#94a3b8">v7: {} Stuecke | {} geschl. Ecken ({} Blumen) | A = {} | {} Kanten (0 Dupl.)</text>"##,
        min_x - pad * 0.7, min_y - pad * 0.38, base_fs * 0.9, placed.len(), closed, flowers_ov, area_a, edges_cnt
    );
    let _ = writeln!(f, "</svg>");
}

fn append_jsonl(path: &str, rec: &Ring2Record, placed: &[ExactHex], edge_cnt: usize) {
    if let Ok(mut f) = OpenOptions::new().create(true).append(true).open(path) {
        let mut cells = String::new();
        for (i, h) in placed.iter().enumerate() {
            if i > 0 { cells.push(','); }
            cells.push_str(&format!(
                r#"{{"id":"{}","kind":"{}","q":{},"r":{},"L":[{},{},{},{},{},{}]}}"#,
                h.label, h.kind, h.q, h.r, h.l[0], h.l[1], h.l[2], h.l[3], h.l[4], h.l[5]
            ));
        }
        let _ = writeln!(
            f,
            r#"{{"A":{},"pieces":{},"closed_corners":{},"overlapping_flowers":{},"unique_edges":{},"cells":[{}]}}"#,
            rec.area_a, rec.total_pieces, rec.closed_corners, rec.overlapping_flowers, edge_cnt, cells
        );
    }
}

struct SharedState {
    best_pieces: usize,
    best_pieces_closed: usize,
    best_pieces_a: i64,
    best_closed: usize,
    best_closed_pieces: usize,
    best_closed_a: i64,
    jsonl_path: String,
}

struct Counters {
    areas_done: AtomicU64,
    total_flowers: AtomicU64,
    multi_dist: [AtomicU64; 8],
    best_pieces_a: AtomicUsize,
    best_closed_a: AtomicUsize,
}

impl Counters {
    fn new() -> Self {
        Counters {
            areas_done: AtomicU64::new(0),
            total_flowers: AtomicU64::new(0),
            multi_dist: Default::default(),
            best_pieces_a: AtomicUsize::new(0),
            best_closed_a: AtomicUsize::new(0),
        }
    }
}

fn commit_hit(rec: Ring2Record, shared: &Mutex<SharedState>, cnt: &Counters, start_time: Instant) {
    let verified = match verify_exact_eisenstein(&rec) {
        Ok(v) => v,
        Err(VerifyErr::Overlap) => return,
        Err(VerifyErr::Fatal(msg)) => {
            eprintln!("[BUG] Exact verifier failed on A={}: {}", rec.area_a, msg);
            return;
        }
    };
    let (placed, edge_cnt) = verified;

    let mut g = shared.lock().unwrap();
    if rec.closed_corners >= 2 || rec.total_pieces >= 17 {
        append_jsonl(&g.jsonl_path, &rec, &placed, edge_cnt);
    }

    let new_p = rec.total_pieces > g.best_pieces
        || (rec.total_pieces == g.best_pieces && rec.closed_corners > g.best_pieces_closed);
    let new_c = rec.closed_corners > g.best_closed
        || (rec.closed_corners == g.best_closed && rec.total_pieces > g.best_closed_pieces);

    if !new_p && !new_c { return; }

    if new_p {
        g.best_pieces = rec.total_pieces;
        g.best_pieces_closed = rec.closed_corners;
        g.best_pieces_a = rec.area_a;
        cnt.best_pieces_a.store(rec.total_pieces, Ordering::Relaxed);
        write_svg_and_cert("best_ring2.svg", "best_ring2_cert.txt", &placed, rec.area_a, rec.closed_corners, rec.overlapping_flowers, edge_cnt);
    }
    if new_c {
        g.best_closed = rec.closed_corners;
        g.best_closed_pieces = rec.total_pieces;
        g.best_closed_a = rec.area_a;
        cnt.best_closed_a.store(rec.closed_corners, Ordering::Relaxed);
        write_svg_and_cert("best_closed_corners.svg", "best_closed_cert.txt", &placed, rec.area_a, rec.closed_corners, rec.overlapping_flowers, edge_cnt);
    }

    let el = start_time.elapsed().as_secs_f64();
    let base = format!("v7_{}pieces_{}closed_A{}", rec.total_pieces, rec.closed_corners, rec.area_a);
    write_svg_and_cert(&format!("{}.svg", base), &format!("{}.txt", base), &placed, rec.area_a, rec.closed_corners, rec.overlapping_flowers, edge_cnt);

    let tag = if new_p && new_c { "STUECK- & MULTI-BLUME-REKORD" } else if new_p { "STUECK-REKORD" } else { "MULTI-BLUME-REKORD" };
    println!("\n========================================================================");
    println!("[{} @ {:.2}s] {} Stuecke | {} geschl. Ecken ({} ueberl. Blumen) | A = {}",
        tag, el, rec.total_pieces, rec.closed_corners, rec.overlapping_flowers, rec.area_a);
    println!("  EXACT i64 VERIFIED: {} Kanten (0 Duplikate, 0 Ueberlappung, exakt 120 deg)", edge_cnt);
    println!("  Gespeichert: {}.svg & {}.txt (+ {})", base, base, g.jsonl_path);
    for h in &placed {
        println!("    {:>2} ({:>2},{:>2}) [{:<13}]: T={:<4} TR={:<4} BR={:<4} B={:<4} BL={:<4} TL={:<4}",
            h.label, h.q, h.r, h.kind, h.l[0], h.l[1], h.l[2], h.l[3], h.l[4], h.l[5]);
    }
    println!("========================================================================\n");
}

#[allow(clippy::too_many_arguments)]
fn process_area(
    area_a: i64,
    mn: i64,
    cap: EdgeCap,
    spf: &SpfTable,
    shared: &Mutex<SharedState>,
    cnt: &Counters,
    start_time: Instant,
    divs: &mut Vec<i64>,
    ent: &mut Vec<CatEntry>,
    off_e: &mut Vec<u32>,
    used: &mut Vec<bool>,
    fwd: &mut Vec<u64>,
    rev: &mut Vec<u64>,
    canon_flowers: &mut Vec<Flower>,
    center_idx: &mut Vec<(u64, u32)>,
) {
    let w = build_catalog(spf, area_a, mn, cap, divs, ent, off_e);
    if ent.len() < 42 {
        cnt.areas_done.fetch_add(1, Ordering::Relaxed);
        return;
    }

    find_all_canonical_flowers(ent, off_e, w, used, fwd, rev, canon_flowers);
    let nf = canon_flowers.len();
    cnt.areas_done.fetch_add(1, Ordering::Relaxed);
    if nf == 0 { return; }

    cnt.total_flowers.fetch_add(nf as u64, Ordering::Relaxed);
    cnt.multi_dist[1].fetch_add(nf as u64, Ordering::Relaxed);

    // ULTRA-LOW-RAM 1x Center-Hash Join Index: ONLY 16 bytes * nf (207x smaller than v6b!)
    center_idx.clear();
    center_idx.reserve(nf);
    for (fid, f) in canon_flowers.iter().enumerate() {
        center_idx.push((hash_hex(f.c), fid as u32));
    }
    center_idx.sort_unstable();

    for f0 in canon_flowers.iter() {
        used.fill(false);
        for &v in &f0.c { used[v as usize] = true; }
        for k in 0..6 { for &v in &f0.p[k] { used[v as usize] = true; } }

        let mut mates: [Vec<Mate>; 6] = Default::default();
        let mut any_mate = false;

        for d in 0..6 {
            let (target_c, rot, flip) = canonicalize_hex(f0.p[d]);
            let th = hash_hex(target_c);
            let mut idx = center_idx.partition_point(|&(h, _)| h < th);
            while idx < center_idx.len() && center_idx[idx].0 == th {
                let fid = center_idx[idx].1 as usize;
                idx += 1;
                let fm = &canon_flowers[fid];
                if fm.c != target_c { continue; }
                // Unique dihedral orientation (rot, flip) maps fm.c -> f0.p[d]!
                if orient_petal(fm, rot, flip, (d + 3) % 6) != f0.c { continue; }
                if orient_petal(fm, rot, flip, (d + 4) % 6) != f0.p[(d + 5) % 6] { continue; }
                if orient_petal(fm, rot, flip, (d + 2) % 6) != f0.p[(d + 1) % 6] { continue; }

                let bl = orient_petal(fm, rot, flip, (d + 5) % 6);
                let cd = orient_petal(fm, rot, flip, d);
                let br = orient_petal(fm, rot, flip, (d + 1) % 6);

                let mut new_e = [0u16; 11];
                let mut nn = 0usize;
                let mut ok = true;
                for &v in &bl {
                    if !used[v as usize] {
                        if new_e[..nn].contains(&v) || nn >= 11 { ok = false; break; }
                        new_e[nn] = v; nn += 1;
                    }
                }
                if !ok { continue; }
                for &v in &br {
                    if !used[v as usize] {
                        if new_e[..nn].contains(&v) || nn >= 11 { ok = false; break; }
                        new_e[nn] = v; nn += 1;
                    }
                }
                if !ok { continue; }
                for &v in &cd {
                    if !used[v as usize] {
                        if new_e[..nn].contains(&v) { continue; }
                        if nn >= 11 { ok = false; break; }
                        new_e[nn] = v; nn += 1;
                    }
                }
                if !ok || nn != 11 { continue; }
                mates[d].push(Mate { b_left: bl, corner: cd, b_right: br, new_e });
                any_mate = true;
            }
        }

        if any_mate {
            fn dfs_mates(
                d: usize,
                mates: &[Vec<Mate>; 6],
                bridges: &mut [Option<Hex>; 6],
                corners: &mut [Option<(Hex, bool)>; 6],
                used: &mut [bool],
                closed_cnt: usize,
                best_combos: &mut Vec<([Option<Hex>; 6], [Option<(Hex, bool)>; 6], usize)>,
                max_closed: &mut usize,
            ) {
                if d == 6 {
                    if closed_cnt > 0 {
                        if closed_cnt > *max_closed { *max_closed = closed_cnt; }
                        best_combos.push((*bridges, *corners, closed_cnt));
                    }
                    return;
                }
                for m in &mates[d] {
                    let bl_idx = (d + 5) % 6;
                    let br_idx = d;
                    if let Some(prev_bl) = bridges[bl_idx] { if prev_bl != m.b_left { continue; } }
                    if let Some(prev_br) = bridges[br_idx] { if prev_br != m.b_right { continue; } }
                    let mut added = [0u16; 11];
                    let mut na = 0usize;
                    let mut ok = true;
                    for &v in &m.new_e {
                        if used[v as usize] {
                            let in_bl = bridges[bl_idx].map_or(false, |h| h.contains(&v));
                            let in_br = bridges[br_idx].map_or(false, |h| h.contains(&v));
                            if !in_bl && !in_br { ok = false; break; }
                        } else {
                            added[na] = v; na += 1;
                        }
                    }
                    if !ok { continue; }

                    let old_bl = bridges[bl_idx];
                    let old_br = bridges[br_idx];
                    bridges[bl_idx] = Some(m.b_left);
                    bridges[br_idx] = Some(m.b_right);
                    corners[d] = Some((m.corner, true));
                    for k in 0..na { used[added[k] as usize] = true; }

                    dfs_mates(d + 1, mates, bridges, corners, used, closed_cnt + 1, best_combos, max_closed);

                    for k in 0..na { used[added[k] as usize] = false; }
                    bridges[bl_idx] = old_bl;
                    bridges[br_idx] = old_br;
                    corners[d] = None;
                }
                dfs_mates(d + 1, mates, bridges, corners, used, closed_cnt, best_combos, max_closed);
            }

            let mut combos = Vec::new();
            let mut max_cl = 0usize;
            let mut b_init = [None; 6];
            let mut c_init = [None; 6];
            dfs_mates(0, &mates, &mut b_init, &mut c_init, used, 0, &mut combos, &mut max_cl);

            if max_cl > 0 {
                cnt.multi_dist[(1 + max_cl).min(7)].fetch_add(1, Ordering::Relaxed);
            }

            combos.sort_by(|a, b| b.2.cmp(&a.2));
            let cur_best_p = cnt.best_pieces_a.load(Ordering::Relaxed);
            let cur_best_c = cnt.best_closed_a.load(Ordering::Relaxed);

            for (b_seed, c_seed, closed_cnt) in combos.into_iter().take(24) {
                if closed_cnt < 2 && closed_cnt < cur_best_c && cur_best_p >= 16 {
                    continue;
                }
                let rec = expand_seed_capfree(area_a, f0, b_seed, c_seed, closed_cnt, ent, off_e);
                if rec.closed_corners >= 2 || rec.total_pieces >= 17 || rec.total_pieces > cur_best_p || rec.closed_corners > cur_best_c {
                    commit_hit(rec, shared, cnt, start_time);
                }
            }
        }
    }
}

fn self_test(spf: &SpfTable) {
    // 1) Verify canonicalize_hex <-> orient_center roundtrip on all 12 orientations
    let sample: Hex = [2, 3, 6, 1, 4, 5];
    for flip in [false, true] {
        for rot in 0..6 {
            let h = orient_center(sample, rot, flip);
            let (ch, rb, fb) = canonicalize_hex(h);
            assert_eq!(orient_center(ch, rb, fb), h, "canonicalize roundtrip failed!");
        }
    }

    let mut divs = Vec::new();
    let mut ent = Vec::new();
    let mut off_e = Vec::new();
    let mut used = Vec::new();
    let mut fwd = Vec::new();
    let mut rev = Vec::new();
    let mut fl = Vec::new();

    // 2) A = 5455: exact 1 canonical 7-flower
    let t0 = Instant::now();
    let w = build_catalog(spf, 5455, 1, EdgeCap::Exhaustive, &mut divs, &mut ent, &mut off_e);
    find_all_canonical_flowers(&ent, &off_e, w, &mut used, &mut fwd, &mut rev, &mut fl);
    assert_eq!(fl.len(), 1);

    // 3) Differential check on A = 108435: verify our 207x smaller 1x-center-hash join finds 3 Triple-Blumen sightings!
    let dummy_shared = Mutex::new(SharedState {
        best_pieces: 99, best_pieces_closed: 99, best_pieces_a: 0,
        best_closed: 99, best_closed_pieces: 99, best_closed_a: 0,
        jsonl_path: String::from("/dev/null"),
    });
    let dummy_cnt = Counters::new();
    dummy_cnt.best_pieces_a.store(99, Ordering::Relaxed);
    dummy_cnt.best_closed_a.store(99, Ordering::Relaxed);
    let mut cidx = Vec::new();
    process_area(
        108435, 1, EdgeCap::Fixed(550), spf, &dummy_shared, &dummy_cnt, t0,
        &mut divs, &mut ent, &mut off_e, &mut used, &mut fwd, &mut rev, &mut fl, &mut cidx,
    );
    let d3 = dummy_cnt.multi_dist[3].load(Ordering::Relaxed);
    assert_eq!(d3, 3, "Differential test failed on A=108435: expected 3 Triple-Blume sightings, got {}", d3);

    println!(
        "Selbsttest OK in {:.2} ms: Dihedral-Roundtrip OK, A=5455 (1 Blume), A=108435 ({} Blumen, exakt 3 Triple-Blumen via 1x-Hash-Join!).",
        t0.elapsed().as_secs_f64() * 1000.0, dummy_cnt.total_flowers.load(Ordering::Relaxed)
    );
}

fn passes_filter(a: i64, filter: &str) -> bool {
    if (a & 3) == 1 { return false; }
    match filter {
        "all"       => true,
        "mod4_3"    => (a & 3) == 3,
        "rich5"     => (a & 3) == 3 && (a % 5) == 0,
        "super5"    => (a & 3) == 3 && (a % 5) == 0 && (a % 3) != 0 && (a % 7) != 0,
        "super25"   => (a & 3) == 3 && (a % 25) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super65"   => (a & 3) == 3 && (a % 65) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super85"   => (a & 3) == 3 && (a % 85) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super1105" => (a & 3) == 3 && (a % 1105) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super221"  => (a & 3) == 3 && (a % 221) == 0 && (a % 3) != 0 && (a % 5) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super_top" => (a & 3) == 3 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0
                       && ((a % 65) == 0 || (a % 85) == 0 || (a % 25) == 0),
        _           => (a & 3) == 3,
    }
}

fn next_valid_a(cur: &AtomicI64, filter: &str, hard_end: i64) -> Option<i64> {
    loop {
        let a = cur.fetch_add(1, Ordering::Relaxed);
        if hard_end > 0 && a > hard_end { return None; }
        if passes_filter(a, filter) { return Some(a); }
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut threads = thread::available_parallelism().map(|n| n.get()).unwrap_or(24);
    let mut start_a: i64 = 200_000;
    let mut end_a: i64 = 4_500_000;
    let mut filter = String::from("super_top");
    let mut mn: i64 = 1;
    let mut cap = EdgeCap::Relative(1.45);
    let mut jsonl_path = String::from("hits_v7.jsonl");
    let mut only_a: Vec<i64> = Vec::new();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => { if i + 1 < args.len() { threads = args[i + 1].parse().unwrap_or(threads); i += 1; } }
            "--start" => { if i + 1 < args.len() { start_a = args[i + 1].parse().unwrap_or(start_a); i += 1; } }
            "--end" => { if i + 1 < args.len() { end_a = args[i + 1].parse().unwrap_or(end_a); i += 1; } }
            "--filter" => { if i + 1 < args.len() { filter = args[i + 1].clone(); i += 1; } }
            "--min-edge" => { if i + 1 < args.len() { mn = args[i + 1].parse().unwrap_or(mn); i += 1; } }
            "--max-edge" => {
                if i + 1 < args.len() {
                    let m: i64 = args[i + 1].parse().unwrap_or(0);
                    cap = if m == 0 { EdgeCap::Exhaustive } else { EdgeCap::Fixed(m) };
                    i += 1;
                }
            }
            "--rel-edge" => {
                if i + 1 < args.len() {
                    let mult: f64 = args[i + 1].parse().unwrap_or(1.45);
                    cap = EdgeCap::Relative(mult);
                    i += 1;
                }
            }
            "--exhaustive" => { cap = EdgeCap::Exhaustive; }
            "--jsonl" => { if i + 1 < args.len() { jsonl_path = args[i + 1].clone(); i += 1; } }
            "--a-file" => {
                if i + 1 < args.len() {
                    match std::fs::read_to_string(&args[i + 1]) {
                        Ok(txt) => only_a.extend(txt.split(|ch: char| ch == ',' || ch.is_whitespace()).filter_map(|t| t.parse::<i64>().ok())),
                        Err(err) => { eprintln!("--a-file {}: {}", args[i + 1], err); return; }
                    }
                    i += 1;
                }
            }
            "--only-a" => {
                if i + 1 < args.len() {
                    only_a = args[i + 1].split(',').filter_map(|s| s.trim().parse::<i64>().ok()).collect();
                    i += 1;
                }
            }
            _ => {}
        }
        i += 1;
    }

    let hard_end = match cap {
        EdgeCap::Fixed(m) => {
            let max_possible_a = 6 * m * m;
            if end_a == 0 || end_a > max_possible_a { max_possible_a } else { end_a }
        }
        _ => end_a,
    };

    let t0 = Instant::now();
    let spf = Arc::new(SpfTable::build());
    println!("SPF-Sieb (bis {}) gebaut in {:.2} ms ({:.1} MB).",
        SPF_MAX, t0.elapsed().as_secs_f64() * 1000.0, (SPF_MAX * 4) as f64 / 1_048_576.0);
    self_test(&spf);

    let cap_str = match cap {
        EdgeCap::Exhaustive => "exakt".to_string(),
        EdgeCap::Fixed(m) => format!("fix<={} (auto-stop A={})", m, 6 * m * m),
        EdgeCap::Relative(r) => format!("{:.2}*sqrt(A) + cap-free auf closed>=2", r),
    };
    if !only_a.is_empty() {
        println!("Starte ring2_hunter_v7 [{} vorgegebene A-Werte] | edge={}..{} | threads={}\n", only_a.len(), mn, cap_str, threads);
    } else {
        println!(
            "Starte ring2_hunter_v7 (1x-Hash-Join · 12M-SPF · Cap-Free) | A={}..{} | filter={} | edge={}..{} | threads={}\n",
            start_a, if hard_end == 0 { "inf".into() } else { hard_end.to_string() }, filter, mn, cap_str, threads
        );
    }

    let shared = Arc::new(Mutex::new(SharedState {
        best_pieces: 0,
        best_pieces_closed: 0,
        best_pieces_a: 0,
        best_closed: 0,
        best_closed_pieces: 0,
        best_closed_a: 0,
        jsonl_path,
    }));
    let cnt = Arc::new(Counters::new());
    let start_time = Instant::now();

    let next_a = Arc::new(AtomicI64::new(start_a));
    let only_list = Arc::new(only_a);
    let only_idx = Arc::new(AtomicUsize::new(0));
    let done_threads = Arc::new(AtomicUsize::new(0));

    let mut handles = Vec::with_capacity(threads);
    for _ in 0..threads {
        let (spfc, nac, olc, oic, shc, cntc, dtc, flt) = (
            Arc::clone(&spf), Arc::clone(&next_a), Arc::clone(&only_list), Arc::clone(&only_idx),
            Arc::clone(&shared), Arc::clone(&cnt), Arc::clone(&done_threads), filter.clone(),
        );
        handles.push(thread::spawn(move || {
            let mut divs = Vec::with_capacity(256);
            let mut ent = Vec::with_capacity(131072);
            let mut off_e = Vec::with_capacity(4096);
            let mut used = Vec::with_capacity(4096);
            let mut fwd = Vec::with_capacity(131072);
            let mut rev = Vec::with_capacity(131072);
            let mut canon_flowers = Vec::with_capacity(4096);
            let mut center_idx = Vec::with_capacity(4096);

            loop {
                let a_opt = if !olc.is_empty() {
                    let idx = oic.fetch_add(1, Ordering::Relaxed);
                    olc.get(idx).copied()
                } else {
                    next_valid_a(&nac, &flt, hard_end)
                };
                let Some(a) = a_opt else { break };
                process_area(
                    a, mn, cap, &spfc, &shc, &cntc, start_time,
                    &mut divs, &mut ent, &mut off_e, &mut used, &mut fwd, &mut rev,
                    &mut canon_flowers, &mut center_idx,
                );
            }
            dtc.fetch_add(1, Ordering::Relaxed);
        }));
    }

    let mut last_print = Instant::now();
    loop {
        thread::sleep(std::time::Duration::from_millis(100));
        let finished = done_threads.load(Ordering::Relaxed) >= threads;
        if finished || last_print.elapsed().as_secs_f64() >= 5.0 {
            last_print = Instant::now();
            let el = start_time.elapsed().as_secs_f64().max(0.001);
            let cur_a = if only_list.is_empty() { next_a.load(Ordering::Relaxed) } else { 0 };
            let ad = cnt.areas_done.load(Ordering::Relaxed);
            let fl = cnt.total_flowers.load(Ordering::Relaxed);
            let d1 = cnt.multi_dist[1].load(Ordering::Relaxed);
            let d2 = cnt.multi_dist[2].load(Ordering::Relaxed);
            let d3 = cnt.multi_dist[3].load(Ordering::Relaxed);
            let d4 = cnt.multi_dist[4].load(Ordering::Relaxed);
            let d5 = cnt.multi_dist[5].load(Ordering::Relaxed);
            let d6 = cnt.multi_dist[6].load(Ordering::Relaxed);
            let d7 = cnt.multi_dist[7].load(Ordering::Relaxed);
            let g = shared.lock().unwrap();
            println!(
                "[Status {:>6.1}s | A~{}] Rekord: {} St. ({} geschl., A={}) | Max-Ecken: {} ({} St.) | A_done: {} ({:.1}/s) | Blumen: {} ({:.0}/s) | Multi-Dist[1..7]: [{},{},{},{},{},{},{}]",
                el, cur_a, g.best_pieces, g.best_pieces_closed, g.best_pieces_a,
                g.best_closed, g.best_closed_pieces,
                ad, ad as f64 / el, fl, fl as f64 / el,
                d1, d2, d3, d4, d5, d6, d7
            );
            drop(g);
            if finished { break; }
        }
    }

    for h in handles { let _ = h.join(); }
    let g = shared.lock().unwrap();
    println!(
        "\nFERTIG in {:.2}s | Bester Stueck-Rekord: {} ({} geschl., A={}) | Meiste geschl. Ecken: {} ({} St., A={})",
        start_time.elapsed().as_secs_f64(),
        g.best_pieces, g.best_pieces_closed, g.best_pieces_a,
        g.best_closed, g.best_closed_pieces, g.best_closed_a
    );
}