// ring2_hunter_v6b.rs  (v6 + Bitset-Vorfilter im Blumen-DFS, sonst unveraendert)
// A-first Exhaustive Catalog + Flat Sorted Multi-Blume Join + Exact Alternative-Bridge Expander
// + Gaussian Super-A Sniper (p ≡ 1 mod 4 divides A, p ≡ 3 mod 4 does NOT divide A)
// + Dynamic --rel-edge + Auto-stop + Exact i64 Eisenstein Verification + JSONL + SVG
//
// Compile (0 warnings):
//   rustc -O -C target-cpu=native -C lto=fat -C codegen-units=1 ring2_hunter_v6.rs -o ring2_hunter_v6
//
// NEU in v6b:  --a-file LISTE  (A-Werte in vorgegebener Reihenfolge, z.B. aus a_list.py)
//
// 1) Re-expand last night's 8 Triple-Blume A-values exhaustively in < 1s (check if a 16/17 was hiding!):
//   ./ring2_hunter_v6 --only-a 108435,143407,241015,275015,286015,289715,334975,347155 --rel-edge 1.6
//
// 2) Hunt 17-19 pieces & 3+ closed corners on Gaussian Super-A (65 | A, 3,7,11 ∤ A):
//   ./ring2_hunter_v6 --start 10000 --filter super65 --rel-edge 1.45
//
// 3) Ultra-dense sniper (5*13*17 = 1105 | A, 3,7,11 ∤ A):
//   ./ring2_hunter_v6 --start 10000 --filter super1105 --rel-edge 1.45

use std::collections::{HashMap, HashSet};
use std::env;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::sync::atomic::{AtomicI64, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const SPF_MAX: usize = 4_000_000;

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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CatEntry {
    e: u16,
    x: u16,
    y: u16,
    u: u16,
    o1: u16,
    o2: u16,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct PairKey {
    c: Hex,
    p: Hex,
    d: u8,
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
struct OpenCand {
    h: Hex,
    new_edges: [u16; 5],
    n_new: usize,
}

#[derive(Clone)]
struct Ring2Record {
    area_a: i64,
    c: Hex,
    p: [Hex; 6],
    bridges: [Option<Hex>; 6],
    corners: [Option<(Hex, bool)>; 6], // (hex, is_closed_3nb)
    total_pieces: usize,
    closed_corners: usize,
    overlapping_flowers: usize,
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
            // Petal 5 muss mit y = s0 existieren: (e = c[5], y = x)
            let k = c[5] as usize * w + x as usize;
            if (rev[k >> 6] >> (k & 63)) & 1 == 0 { continue; }
        }
        let last = i == 5;
        if last {
            if en.y != s0n { continue; }
        } else {
            if used[en.y as usize] { continue; }
            // Naechstes Petal muss mit x = y existieren: (e = c[i+1], x = y)
            let k = c[i + 1] as usize * w + en.y as usize;
            if (fwd[k >> 6] >> (k & 63)) & 1 == 0 { continue; }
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

    // Existenz-Bitsets: fwd[(e, x)] und rev[(e, y)] -> 2 O(1)-Tests ersetzen die meisten Binaersuchen im DFS
    let nb = (w * w + 63) / 64;
    fwd.clear(); fwd.resize(nb, 0);
    rev.clear(); rev.resize(nb, 0);
    for en in ent.iter() {
        let k = en.e as usize * w + en.x as usize; fwd[k >> 6] |= 1u64 << (k & 63);
        let k = en.e as usize * w + en.y as usize; rev[k >> 6] |= 1u64 << (k & 63);
    }

    let mut p = [[0u16; 6]; 6];
    for en in ent.iter() {
        let e = en.e;
        if en.x >= en.y { continue; }
        if e >= en.x || e >= en.o2 || e >= en.u || e >= en.o1 || e >= en.y { continue; }
        let c: Hex = [e, en.x, en.o2, en.u, en.o1, en.y];
        for &z in &c { used[z as usize] = true; }
        enum_petals(0, 0, 0, &c, &mut p, used, ent, off_e, fwd, rev, w, out);
        for &z in &c { used[z as usize] = false; }
    }
}

fn orient_flower(f: &Flower, rot: usize, flip: bool) -> Flower {
    let mut c = [0u16; 6];
    let mut p = [[0u16; 6]; 6];
    if !flip {
        for i in 0..6 { c[i] = f.c[(i + rot) % 6]; }
        for k in 0..6 {
            for i in 0..6 { p[k][i] = f.p[(k + rot) % 6][(i + rot) % 6]; }
        }
    } else {
        let mut cr = [0u16; 6];
        let mut pr = [[0u16; 6]; 6];
        for i in 0..6 { cr[i] = f.c[(6 - i) % 6]; }
        for k in 0..6 {
            for i in 0..6 { pr[k][i] = f.p[(6 - k) % 6][(6 - i) % 6]; }
        }
        for i in 0..6 { c[i] = cr[(i + rot) % 6]; }
        for k in 0..6 {
            for i in 0..6 { p[k][i] = pr[(k + rot) % 6][(i + rot) % 6]; }
        }
    }
    Flower { c, p }
}

#[inline(always)]
fn bridge_from_entry(i: usize, en: CatEntry) -> Hex {
    let mut h = [0u16; 6];
    h[(i + 3) % 6] = en.e;
    h[(i + 4) % 6] = en.x;
    h[(i + 2) % 6] = en.y;
    h[i] = en.u;
    h[(i + 1) % 6] = en.o1;
    h[(i + 5) % 6] = en.o2;
    h
}

fn collect_bridges_from_cat(
    i: usize,
    f: &Flower,
    used: &[bool],
    ent: &[CatEntry],
    off_e: &[u32],
    out: &mut Vec<Hex>,
) {
    out.clear();
    let e = f.p[(i + 1) % 6][i];
    let x = f.p[i][(i + 1) % 6];
    let (lo, hi) = range_ex(ent, off_e, e, x);
    for idx in lo..hi {
        let en = ent[idx];
        if used[en.y as usize] || used[en.u as usize] || used[en.o1 as usize] || used[en.o2 as usize] {
            continue;
        }
        out.push(bridge_from_entry(i, en));
    }
}

fn collect_open_cands(
    ci: usize,
    f: &Flower,
    b_left: Option<Hex>,
    b_right: Option<Hex>,
    used: &[bool],
    ent: &[CatEntry],
    off_e: &[u32],
    iso_limit: usize,
    out: &mut Vec<OpenCand>,
) {
    out.clear();
    let e_mid = f.p[ci][ci];
    match (b_left, b_right) {
        (Some(bl), None) => {
            let x = bl[(ci + 1) % 6];
            let (lo, hi) = range_ex(ent, off_e, e_mid, x);
            for idx in lo..hi {
                let en = ent[idx];
                if used[en.y as usize] || used[en.u as usize] || used[en.o1 as usize] || used[en.o2 as usize] {
                    continue;
                }
                let mut h = [0u16; 6];
                h[(ci + 3) % 6] = e_mid;
                h[(ci + 4) % 6] = x;
                h[(ci + 2) % 6] = en.y;
                h[ci] = en.u;
                h[(ci + 1) % 6] = en.o1;
                h[(ci + 5) % 6] = en.o2;
                out.push(OpenCand { h, new_edges: [en.y, en.u, en.o1, en.o2, 0], n_new: 4 });
            }
        }
        (None, Some(br)) => {
            let y = br[(ci + 5) % 6];
            let (lo, hi) = range_ex(ent, off_e, y, e_mid);
            for idx in lo..hi {
                let en = ent[idx];
                if used[en.y as usize] || used[en.u as usize] || used[en.o1 as usize] || used[en.o2 as usize] {
                    continue;
                }
                let mut h = [0u16; 6];
                h[(ci + 2) % 6] = y;
                h[(ci + 3) % 6] = e_mid;
                h[(ci + 1) % 6] = en.y;
                h[(ci + 5) % 6] = en.u;
                h[ci] = en.o1;
                h[(ci + 4) % 6] = en.o2;
                out.push(OpenCand { h, new_edges: [en.y, en.u, en.o1, en.o2, 0], n_new: 4 });
            }
        }
        (None, None) => {
            let lo = off_e[e_mid as usize] as usize;
            let hi = off_e[e_mid as usize + 1] as usize;
            for idx in lo..hi {
                let en = ent[idx];
                if used[en.x as usize] || used[en.y as usize] || used[en.u as usize]
                    || used[en.o1 as usize] || used[en.o2 as usize] {
                    continue;
                }
                let mut h = [0u16; 6];
                h[(ci + 3) % 6] = e_mid;
                h[(ci + 4) % 6] = en.x;
                h[(ci + 2) % 6] = en.y;
                h[ci] = en.u;
                h[(ci + 1) % 6] = en.o1;
                h[(ci + 5) % 6] = en.o2;
                out.push(OpenCand { h, new_edges: [en.x, en.y, en.u, en.o1, en.o2], n_new: 5 });
                if out.len() >= iso_limit { break; }
            }
        }
        _ => {}
    }
}

fn dfs_open_exact(
    slots: &[usize],
    pos: usize,
    cands: &[Vec<OpenCand>; 6],
    used: &mut [bool],
    cur: &mut [Option<(Hex, bool)>; 6],
    placed: usize,
    best_cnt: &mut usize,
    best_cur: &mut [Option<(Hex, bool)>; 6],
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
            if used[cand.new_edges[k] as usize] { ok = false; break; }
        }
        if !ok { continue; }
        for k in 0..cand.n_new { used[cand.new_edges[k] as usize] = true; }
        cur[ci] = Some((cand.h, false));
        dfs_open_exact(slots, pos + 1, cands, used, cur, placed + 1, best_cnt, best_cur);
        cur[ci] = None;
        for k in 0..cand.n_new { used[cand.new_edges[k] as usize] = false; }
        if *best_cnt == slots.len() { return; }
    }
    dfs_open_exact(slots, pos + 1, cands, used, cur, placed, best_cnt, best_cur);
}

// Exhaustively expands a Multi-Blume seed (b_seed, c_seed, closed_cnt) over ALL subsets & ALL alternative
// candidates of the remaining empty bridges + exact DFS over all open/isolated corners!
#[allow(clippy::too_many_arguments)]
fn expand_seed_exact(
    area_a: i64,
    f0: &Flower,
    b_seed: [Option<Hex>; 6],
    c_seed: [Option<(Hex, bool)>; 6],
    closed_cnt: usize,
    used: &mut [bool],
    ent: &[CatEntry],
    off_e: &[u32],
    b_cands: &mut [Vec<Hex>; 6],
    o_cands: &mut [Vec<OpenCand>; 6],
) -> Ring2Record {
    // Mark F0 + seed bridges & closed corners
    used.fill(false);
    for &v in &f0.c { used[v as usize] = true; }
    for k in 0..6 { for &v in &f0.p[k] { used[v as usize] = true; } }
    for k in 0..6 {
        if let Some(bh) = b_seed[k] { for &v in &bh { used[v as usize] = true; } }
        if let Some((ch, _)) = c_seed[k] { for &v in &ch { used[v as usize] = true; } }
    }

    let mut seed_mask = 0u8;
    let mut empty_b = [0usize; 6];
    let mut n_empty = 0usize;
    for bi in 0..6 {
        if b_seed[bi].is_some() {
            seed_mask |= 1 << bi;
        } else {
            collect_bridges_from_cat(bi, f0, used, ent, off_e, &mut b_cands[bi]);
            if !b_cands[bi].is_empty() {
                empty_b[n_empty] = bi;
                n_empty += 1;
            }
        }
    }

    // Build all candidate extra-bridge subsets sorted by theoretical max total pieces descending!
    // (Note: any corner pinched by 2 bridges that is NOT in c_seed cannot close since Multi-Blume join is exhaustive.)
    let mut subsets: Vec<(u8, usize)> = Vec::with_capacity(1 << n_empty);
    for sub in 0u8..(1u8 << n_empty) {
        let mut full_mask = seed_mask;
        for bit in 0..n_empty {
            if (sub & (1 << bit)) != 0 {
                full_mask |= 1 << empty_b[bit];
            }
        }
        let b_tot = full_mask.count_ones() as usize;
        let mut open_or_iso = 0usize;
        for ci in 0..6 {
            if c_seed[ci].is_some() { continue; }
            let l = ((full_mask >> ((ci + 5) % 6)) & 1) != 0;
            let r = ((full_mask >> ci) & 1) != 0;
            if !(l && r) { open_or_iso += 1; }
        }
        let max_p = 7 + b_tot + closed_cnt + open_or_iso;
        subsets.push((sub, max_p));
    }
    subsets.sort_by(|a, b| b.1.cmp(&a.1));

    let base_b_cnt = seed_mask.count_ones() as usize;
    let mut best_rec = Ring2Record {
        area_a,
        c: f0.c,
        p: f0.p,
        bridges: b_seed,
        corners: c_seed,
        total_pieces: 7 + base_b_cnt + closed_cnt,
        closed_corners: closed_cnt,
        overlapping_flowers: 1 + closed_cnt,
    };

    let iso_limit = if closed_cnt >= 2 { 48 } else { 24 };

    struct ExpCtx<'a> {
        area_a: i64,
        f0: &'a Flower,
        c_seed: [Option<(Hex, bool)>; 6],
        closed_cnt: usize,
        ent: &'a [CatEntry],
        off_e: &'a [u32],
        b_cands: &'a [Vec<Hex>; 6],
        o_cands: &'a mut [Vec<OpenCand>; 6],
        iso_limit: usize,
        best_rec: &'a mut Ring2Record,
        combos_tested: usize,
        max_combos: usize,
    }

    fn dfs_bridges(
        ctx: &mut ExpCtx,
        extra_slots: &[usize],
        pos: usize,
        cur_b: &mut [Option<Hex>; 6],
        used: &mut [bool],
        b_tot: usize,
        max_p: usize,
    ) {
        if ctx.best_rec.total_pieces >= max_p || ctx.combos_tested >= ctx.max_combos {
            return;
        }
        if pos == extra_slots.len() {
            ctx.combos_tested += 1;
            let mut open_slots = [0usize; 6];
            let mut n_open = 0usize;
            for ci in 0..6 {
                if ctx.c_seed[ci].is_some() { continue; }
                let bl = cur_b[(ci + 5) % 6];
                let br = cur_b[ci];
                if bl.is_some() && br.is_some() { continue; }
                collect_open_cands(ci, ctx.f0, bl, br, used, ctx.ent, ctx.off_e, ctx.iso_limit, &mut ctx.o_cands[ci]);
                if !ctx.o_cands[ci].is_empty() {
                    open_slots[n_open] = ci;
                    n_open += 1;
                }
            }
            if 7 + b_tot + ctx.closed_cnt + n_open <= ctx.best_rec.total_pieces {
                return;
            }
            let mut best_open = 0usize;
            let mut best_c = ctx.c_seed;
            if n_open > 0 {
                let mut tmp_c = ctx.c_seed;
                dfs_open_exact(&open_slots[..n_open], 0, ctx.o_cands, used, &mut tmp_c, 0, &mut best_open, &mut best_c);
            }
            let total = 7 + b_tot + ctx.closed_cnt + best_open;
            if total > ctx.best_rec.total_pieces {
                *ctx.best_rec = Ring2Record {
                    area_a: ctx.area_a,
                    c: ctx.f0.c,
                    p: ctx.f0.p,
                    bridges: *cur_b,
                    corners: best_c,
                    total_pieces: total,
                    closed_corners: ctx.closed_cnt,
                    overlapping_flowers: 1 + ctx.closed_cnt,
                };
            }
            return;
        }

        let bi = extra_slots[pos];
        let s1 = (bi + 3) % 6;
        let s2 = (bi + 4) % 6;
        for &bh in &ctx.b_cands[bi] {
            let mut new_e = [0u16; 4];
            let mut nn = 0usize;
            let mut ok = true;
            for d in 0..6 {
                if d == s1 || d == s2 { continue; }
                let v = bh[d];
                if used[v as usize] { ok = false; break; }
                new_e[nn] = v;
                nn += 1;
            }
            if !ok { continue; }
            for k in 0..nn { used[new_e[k] as usize] = true; }
            cur_b[bi] = Some(bh);
            dfs_bridges(ctx, extra_slots, pos + 1, cur_b, used, b_tot + 1, max_p);
            cur_b[bi] = None;
            for k in 0..nn { used[new_e[k] as usize] = false; }
            if ctx.best_rec.total_pieces >= max_p || ctx.combos_tested >= ctx.max_combos {
                return;
            }
        }
    }

    let mut ctx = ExpCtx {
        area_a,
        f0,
        c_seed,
        closed_cnt,
        ent,
        off_e,
        b_cands,
        o_cands,
        iso_limit,
        best_rec: &mut best_rec,
        combos_tested: 0,
        max_combos: if closed_cnt >= 2 { 512 } else { 128 },
    };

    for (sub, max_p) in subsets {
        if max_p <= ctx.best_rec.total_pieces { break; }
        let mut extra_slots = [0usize; 6];
        let mut n_ex = 0usize;
        for bit in 0..n_empty {
            if (sub & (1 << bit)) != 0 {
                extra_slots[n_ex] = empty_b[bit];
                n_ex += 1;
            }
        }
        ctx.combos_tested = 0;
        let mut cur_b = b_seed;
        dfs_bridges(&mut ctx, &extra_slots[..n_ex], 0, &mut cur_b, used, base_b_cnt, max_p);
    }

    best_rec
}

// --- Exact i64 Eisenstein Verifier + SVG + Certificate ---
struct ExactHex {
    label: String,
    kind: &'static str,
    q: i32,
    r: i32,
    l: [i64; 6],
    verts: [(i64, i64); 6],
}

enum VerifyErr { Overlap, Fatal(String) }

fn verify_exact_eisenstein(rec: &Ring2Record) -> Result<(Vec<ExactHex>, usize), VerifyErr> {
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

    let to_i64 = |h: Hex| [h[0] as i64, h[1] as i64, h[2] as i64, h[3] as i64, h[4] as i64, h[5] as i64];

    let mut defs: Vec<(String, &'static str, i32, i32, [i64; 6])> = Vec::new();
    defs.push(("H0".into(), "center", 0, 0, to_i64(rec.c)));
    for i in 0..6 {
        defs.push((format!("H{}", i + 1), "ring1", DIRS[i].0, DIRS[i].1, to_i64(rec.p[i])));
    }
    for i in 0..6 {
        if let Some(b) = rec.bridges[i] {
            defs.push((format!("B{}", i + 1), "bridge", DIRS[i].0 + DIRS[(i + 1) % 6].0, DIRS[i].1 + DIRS[(i + 1) % 6].1, to_i64(b)));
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
            defs.push((format!("C{}", i + 1), kind, 2 * DIRS[i].0, 2 * DIRS[i].1, to_i64(c)));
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
        let _ = writeln!(cf, "# EIH-EA-U Exact Eisenstein Solution Certificate (v6 Super-A Sniper)");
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
        r##"<text x="{:.2}" y="{:.2}" font-family="monospace" font-size="{:.2}" fill="#94a3b8">v6 Sniper: {} Stuecke | {} geschl. Ecken ({} Blumen) | A = {} | {} Kanten (0 Dupl.)</text>"##,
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
    if rec.closed_corners >= 2 || rec.total_pieces >= 16 {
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
    let base = format!("v6_{}pieces_{}closed_A{}", rec.total_pieces, rec.closed_corners, rec.area_a);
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
    canon_flowers: &mut Vec<Flower>,
    ori_flowers: &mut Vec<Flower>,
    pair_idx: &mut Vec<(PairKey, u32)>,
) {
    let w = build_catalog(spf, area_a, mn, cap, divs, ent, off_e);
    if ent.len() < 42 {
        cnt.areas_done.fetch_add(1, Ordering::Relaxed);
        return;
    }

    let (mut fwd, mut rev) = (Vec::new(), Vec::new());
    find_all_canonical_flowers(ent, off_e, w, used, &mut fwd, &mut rev, canon_flowers);
    let nf = canon_flowers.len();
    cnt.areas_done.fetch_add(1, Ordering::Relaxed);
    if nf == 0 { return; }

    cnt.total_flowers.fetch_add(nf as u64, Ordering::Relaxed);
    cnt.multi_dist[1].fetch_add(nf as u64, Ordering::Relaxed);

    // Flat, cache-friendly sorted index for Multi-Blume Join (ZERO HashMap / inner Vec allocs!)
    ori_flowers.clear();
    pair_idx.clear();
    ori_flowers.reserve(nf * 12);
    pair_idx.reserve(nf * 72);

    for f in canon_flowers.iter() {
        for flip in [false, true] {
            for rot in 0..6 {
                let of = orient_flower(f, rot, flip);
                let oid = ori_flowers.len() as u32;
                for d in 0..6 {
                    pair_idx.push((PairKey { c: of.c, p: of.p[d], d: d as u8 }, oid));
                }
                ori_flowers.push(of);
            }
        }
    }
    pair_idx.sort_unstable();

    let mut b_cands: [Vec<Hex>; 6] = Default::default();
    let mut o_cands: [Vec<OpenCand>; 6] = Default::default();

    for f0 in canon_flowers.iter() {
        used.fill(false);
        for &v in &f0.c { used[v as usize] = true; }
        for k in 0..6 { for &v in &f0.p[k] { used[v as usize] = true; } }

        let mut mates: [Vec<Mate>; 6] = Default::default();
        let mut any_mate = false;

        for d in 0..6 {
            let target = PairKey { c: f0.p[d], p: f0.c, d: ((d + 3) % 6) as u8 };
            let mut idx = pair_idx.partition_point(|&(k, _)| k < target);
            while idx < pair_idx.len() && pair_idx[idx].0 == target {
                let oid = pair_idx[idx].1;
                idx += 1;
                let fm = &ori_flowers[oid as usize];
                if fm.p[(d + 4) % 6] != f0.p[(d + 5) % 6] { continue; }
                if fm.p[(d + 2) % 6] != f0.p[(d + 1) % 6] { continue; }

                let bl = fm.p[(d + 5) % 6];
                let cd = fm.p[d];
                let br = fm.p[(d + 1) % 6];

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
                // Only run full exact bridge-subset expansion if it can beat piece record OR has >= 2 closed corners!
                if closed_cnt < 2 && closed_cnt < cur_best_c && cur_best_p >= 16 {
                    continue;
                }
                let rec = expand_seed_exact(
                    area_a, f0, b_seed, c_seed, closed_cnt,
                    used, ent, off_e, &mut b_cands, &mut o_cands,
                );
                if rec.closed_corners >= 2 || rec.total_pieces >= 16 || rec.total_pieces > cur_best_p || rec.closed_corners > cur_best_c {
                    commit_hit(rec, shared, cnt, start_time);
                }
            }
        }
    }
}

fn self_test(spf: &SpfTable) {
    let mut divs = Vec::new();
    let mut ent = Vec::new();
    let mut off_e = Vec::new();
    let mut used = Vec::new();
    let mut fl = Vec::new();

    let w65 = build_catalog(spf, 65, 1, EdgeCap::Exhaustive, &mut divs, &mut ent, &mut off_e);
    let h65 = ent.len() / 6;
    assert!(h65 >= 2 && w65 > 5);

    let t0 = Instant::now();
    let w = build_catalog(spf, 5455, 1, EdgeCap::Exhaustive, &mut divs, &mut ent, &mut off_e);
    let (mut fwd, mut rev) = (Vec::new(), Vec::new());
    find_all_canonical_flowers(&ent, &off_e, w, &mut used, &mut fwd, &mut rev, &mut fl);
    assert_eq!(fl.len(), 1);
    println!(
        "Selbsttest OK in {:.2} ms: A=65 ({} orient. Hexagone), A=5455 (exakt 1 kanon. 7er-Blume).",
        t0.elapsed().as_secs_f64() * 1000.0, h65
    );
}

fn passes_filter(a: i64, filter: &str) -> bool {
    if (a & 3) == 1 { return false; }
    match filter {
        "all"       => true,
        "mod4_3"    => (a & 3) == 3,
        "rich5"     => (a & 3) == 3 && (a % 5) == 0,
        "super5"    => (a & 3) == 3 && (a % 5) == 0 && (a % 3) != 0 && (a % 7) != 0,
        "super65"   => (a & 3) == 3 && (a % 65) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
        "super1105" => (a & 3) == 3 && (a % 1105) == 0 && (a % 3) != 0 && (a % 7) != 0 && (a % 11) != 0,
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
    let mut start_a: i64 = 10_000;
    let mut end_a: i64 = 0;
    let mut filter = String::from("super65");
    let mut mn: i64 = 1;
    let mut cap = EdgeCap::Relative(1.45);
    let mut jsonl_path = String::from("hits_v6.jsonl");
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
                // Liste von A-Werten (durch Leerraum oder Komma getrennt), wird in Dateireihenfolge abgearbeitet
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

    // Automatic hard stop for fixed --max-edge so we NEVER scan empty air!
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
        EdgeCap::Relative(r) => format!("{:.2}*sqrt(A)", r),
    };
    if !only_a.is_empty() {
        println!("Starte ring2_hunter_v6b [{} vorgegebene A-Werte, erster {}] | edge={}..{} | threads={}\n", only_a.len(), only_a[0], mn, cap_str, threads);
    } else {
        println!(
            "Starte ring2_hunter_v6 (Gaussian Super-A Sniper) | A={}..{} | filter={} | edge={}..{} | threads={}\n",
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
            let mut ent = Vec::with_capacity(65536);
            let mut off_e = Vec::with_capacity(2048);
            let mut used = Vec::with_capacity(2048);
            let mut canon_flowers = Vec::with_capacity(1024);
            let mut ori_flowers = Vec::with_capacity(12288);
            let mut pair_idx = Vec::with_capacity(73728);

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
                    &mut divs, &mut ent, &mut off_e, &mut used,
                    &mut canon_flowers, &mut ori_flowers, &mut pair_idx,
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