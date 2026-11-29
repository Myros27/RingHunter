# RingHunter

<p align="center"><img src="results/early_13pieces_0closed_A38075.svg" width="460" alt="13-cell patch shaped like a crab"></p>
<p align="center"><sub>13 equiangular hexagons with integer edges, all of normalised area <i>A</i> = 38 075;
54 edges with 54 pairwise distinct lengths (6 &hellip; 305); no overlaps. Found by an early solver version.
Certificate: <a href="results/early_13pieces_0closed_A38075.txt"><code>early_13pieces_0closed_A38075.txt</code></a>.</sub></p>

Exact search for **equal-area tilings by 120°-hexagons with integer edges and globally
unique edge lengths** (problem *EIH-EA-U*), and a collection of independently verifiable
records, statistics and side results.

The precise problem statement is in [`PROBLEM.txt`](PROBLEM.txt). In short:

* every cell is an equiangular hexagon with integer edges `L = (T, TR, BR, B, BL, TL) ≥ 1`,
  closure `T − B = BR − TL = BL − TR = k`;
* normalised area `A = (T+TR+TL)² − TR² − TL² − B²` (real area `√3/4 · A`);
* cells tile a patch `V` of the hexagonal grid edge-to-edge without overlap, **all cells have
  the same area A**, and **all edge lengths in the whole tiling are pairwise distinct** (U),
  which forces every cell to be non-regular (`k ≠ 0`).

`V_1` is one cell, `V_2` the 7-cell "flower", `V_3` the 19-cell "ring".
**Whether `V_3` admits a solution is open.** This repository documents how far we got.

Every certificate in [`results/`](results/) can be re-checked with nothing but Python's
standard library:

```
python3 scripts/verify_certificates.py
```

The checks are exact integer arithmetic on Eisenstein-lattice vertices: closure, vertex walk,
shoelace area = formula = `A` for every cell, shared edges with identical endpoints,
no T-junctions, separating-axis test for overlap, edge-length uniqueness, connectivity,
and the header counts.

---

## 1. Records

### V_1 and V_2 (minimal areas)

| patch | min A | example | how it was established |
|---|---|---|---|
| `V_1` (1 cell) | **65** | `L = (2,3,6,1,4,5)` | brute force over all edge lengths ≤ 79 (any edge ≥ 60 already forces A ≥ 242) |
| `V_2` (7-flower) | **5455** | [`v5_10pieces_0closed_A5455`](results/v5_10pieces_0closed_A5455.txt) | exhaustive hexagon catalog, see below |

For `V_2` the minimum `A = 5455` has 30 distinct edges using lengths from 1 to 89, and it is
unique up to the 12 dihedral symmetries. Re-checked with `ring2_hunter_v7 --exhaustive`:
all 4090 areas `A < 5455` with `A ≢ 1 (mod 4)` contain no 7-flower, and `A = 5455` contains
exactly one canonical flower. Areas `A ≡ 1 (mod 4)` are excluded by a parity lemma
(no complete 7-flower exists for `A ≡ 1 mod 4`). The solver assumes that lemma; this repository
does not contain a machine-checked proof of it.

<p align="center"><img src="results/v5_10pieces_0closed_A5455.svg" width="420" alt="minimal 7-flower A=5455"></p>

### Inside V_3 (ring 2 records)

All of these pass `verify_certificates.py` (U holds, 0 overlaps).

| cells | closed corners | overlapping 7-flowers | edges | A | certificate |
|---|---|---|---|---|---|
| 16 | 0 | 1 | 66 | 115 795 | [`v5_16pieces_0closed_A115795`](results/v5_16pieces_0closed_A115795.txt) |
| 16 | 1 | 2 | 65 | 86 131 | [`v5_16pieces_1closed_A86131`](results/v5_16pieces_1closed_A86131.txt) |
| 16 | 2 | 3 | 64 | 493 195 | [`v7_16pieces_2closed_A493195`](results/v7_16pieces_2closed_A493195.txt) |
| 16 | 2 | 3 | 65 | 751 075 | [`v6_16pieces_2closed_A751075`](results/v6_16pieces_2closed_A751075.txt) |
| **17** | 2 | 3 | 68 | **726 331** | [`v7_17pieces_2closed_A726331`](results/v7_17pieces_2closed_A726331.txt) |
| 17 | 2 | 3 | 68 | 1 219 915 | [`v7_17pieces_2closed_A1219915`](results/v7_17pieces_2closed_A1219915.txt) |
| 17 | 2 | 3 | 68 | 1 294 075 | [`v6_17pieces_2closed_A1294075`](results/v6_17pieces_2closed_A1294075.txt) |
| 17 | 2 | 3 | 68 | 2 824 835 | [`v6_17pieces_2closed_A2824835`](results/v6_17pieces_2closed_A2824835.txt) |
| 16 | **3** | **4** | 63 | 2 362 795 | [`v7_16pieces_3closed_A2362795`](results/v7_16pieces_3closed_A2362795.txt) |
| 16 | 3 (+ all 6 bridges) | 4 | 63 | 2 362 795 | [`v7_16pieces_3closed_6bridges_A2362795`](results/v7_16pieces_3closed_6bridges_A2362795.txt) |
| 16 | 3 (+ all 6 bridges) | 4 | 63 | 3 818 075 | [`v7_16pieces_3closed_A3818075`](results/v7_16pieces_3closed_A3818075.txt) |

* **Most cells in V_3: 17** (2 closed corners, i.e. 3 overlapping 7-flowers, 4 bridges and
  4 open corners). Smallest area found: `A = 726 331` (a prime, `≡ 3 mod 4`). The run that found it
  covered every `A ≡ 3 (mod 4)` up to 1 219 915 with the edge cap `1.45·√A` and found no smaller
  17-cell patch. Because of the cap this is not a proven minimum.
  Outside `V_3` (free growth in the plane) these 17-cell patches extend immediately to 21+ cells;
  that is not part of this repository.
* **Most closed corners in V_3: 3** (4 overlapping 7-flowers), 16 cells, 63 distinct edges.
  Two independent examples so far: `A = 2 362 795` (5 bridges) and `A = 3 818 075`
  (all 6 bridges, closed corners `C2, C4, C6` alternating with empty ones). In the second one the
  best integer choice for the empty corner `C5` misses the area by only **646**.
* **No single-cell extension.** For all 16- and 17-cell certificates here, we searched every way to
  add one ring-2 cell, also after first removing one ring-2 cell, up to two steps deep.
  Each free position has at most one free parameter, so the search is exact.
  No extension satisfies (U) and is overlap-free.
* **The missing bridge.** Removing the open corner `C2` from the 3-corner record, the missing
  bridge `B2` has exactly **3** solutions that keep (U) and are overlap-free.
  `B2 = [1351, 23, 897, 968, 406, 514]` gives a complete 6-bridge shell around ring 1
  (16 cells, all 6 bridges, 3 closed corners). Closing the 4th corner `C2` would then need
  `TR² = 498 703`, which is **267** more than `706² = 498 436`.
  Reproduce with `python3 scripts/b2_shell_variant.py`.

<p align="center">
<img src="results/v7_17pieces_2closed_A726331.svg" width="440" alt="17 cells, A=726331">
<img src="results/v6_17pieces_2closed_A2824835.svg" width="440" alt="17 cells, A=2824835">
</p>
<p align="center">
<img src="results/v7_16pieces_3closed_A2362795.svg" width="440" alt="3 closed corners, A=2362795">
<img src="results/v7_16pieces_3closed_A3818075.svg" width="440" alt="3 closed corners and 6 bridges, A=3818075">
</p>

---

## 2. Statistics over 2.9 billion 7-flowers, and what they suggest for V_3

One v7 run (`--start 200000 --end 3000000 --filter super5`, 24 threads, 6749 s) processed
**80 001** areas (`A ≡ 3 mod 4`, `5 | A`, `3 ∤ A`, `7 ∤ A`) and joined every canonical
7-flower with all others of the same area
([log excerpt](results/runs/v7_super5_run_A200000-3000000.txt)):

| overlapping flowers | closed corners | χ | count |
|---|---|---|---|
| 1 | 0 | +4 | 1 506 794 603 |
| 2 | 1 | +3 | 2 806 334 |
| 3 | 2 | +2 | 2 236 |
| 4 | 3 | +1 | 1 |
| 5–7 | 4–6 | ≤ 0 | 0 |

From the first step, the closing rate of a single corner is
`p = 2 806 334 / (6 · 1 506 794 603) ≈ 3.10·10⁻⁴`. A model where corners close
independently predicts `15 p² N ≈ 2178` flowers with 2 closed corners (measured: 2236) and
`20 p³ N ≈ 0.90` with 3 (measured: 1). So the data shows the corners closing
independently, with no hidden excess.

Extrapolating the same model to the generic 19-ring (6 closed corners, χ = −2), the expected
count over all of ℕ is a convergent sum (`∫ M⁻³ dM`). Our estimate is about **10⁻¹⁰**.
This is a heuristic, not a proof of non-existence.

A second series of runs (2026-11-29, 12 threads, logs in [`results/runs/`](results/runs/))
covered three further area classes and agrees with the same model:

| run | areas | flowers N | p | 2 corners: predicted / measured | 3 corners: predicted / measured |
|---|---|---|---|---|---|
| `mod4_3`, A ≤ 1 219 915 | 304 979 | 514 522 753 | 2.72·10⁻⁴ | 573 / 542 | 0.21 / 0 |
| `super221` (13·17 \| A, 5 ∤ A), A ≤ 4.5M | 2 117 | 53 175 220 | 2.76·10⁻⁴ | 61 / 70 | 0.02 / 0 |
| `super_top`, 3M < A ≤ 4.5M | 11 885 | 807 087 167 | 2.92·10⁻⁴ | 1031 / 1037 | 0.40 / 1 |

Reaching 4 closed corners, which 18 cells in `V_3` require, would by this model take about
`1/(15 p⁴) ≈ 10¹³` flowers (for p ≈ 2.9–3.1·10⁻⁴), which is one to two CPU-years at the current speed.

---

## 3. Number theory: why some areas are rich in flowers

The A-first solvers (v5+) enumerate, for a fixed `A`, all hexagons via the factorisation

```
2 (e + x)(e + y) = A + e² + u²
```

(with the sharp bound `u ≤ (A − 3)/8`). How many pairs `(e, u)` give a valid factorisation
depends on how `A` splits in the Gaussian integers ℤ[i]:

* each prime `p ≡ 1 (mod 4)` dividing `A` (5, 13, 17, …) raises the number of residue pairs
  with `p | N` from `p − 1` to `2p − 1`. This boost compounds with the number of cells;
* each prime `p ≡ 3 (mod 4)` dividing `A` (3, 7, 11, …) lowers it from `p + 1` to `1`.
  For example, `3 | A` cuts the number of 7-flowers to about 0.18×.

So areas with `A ≡ 3 (mod 4)`, `3, 7, 11 ∤ A`, divisible by `5·13`, `5·17` or `5·13·17`
are especially rich (the solver filters `super5`, `super65`, `super85`, `super221`, `super1105`, `super_top`).

---

## 4. Side result: infinitely many non-regular equal-area 19-rings (without U)

If (U) is dropped, `V_3` can be filled. With **chiral C₆ symmetry** (60° rotation, no
reflection), a regular 7-flower core of side `s`, bridges `B_j` and corners `C_j`, put
`D = 1 − T(B₁)/s`. Closure, the shared edges and equal area reduce everything to

```
8 c² = D⁴ + 12 D² + 8            (c = T(C₁)/s)
```

which is birational to the elliptic curve

```
E :  Y² = X³ + 6X² − 8X − 48 = (X + 6)(X² − 8),     D = 4(X + 6)/Y,   c = 1 − X·D²/8.
```

* `P = (−4, 4) ∈ E`, `2P = (3, 3)`, `3P = (−244/49, −1420/343)`. Since `E` has integral
  coefficients, the (generalised) Nagell–Lutz theorem says that torsion points have integral
  coordinates. `3P` is not integral, so **P has infinite order**.
* The sign flip `c → −c` is translation by the 2-torsion point `T = (−6, 0)`. So each `k`
  gives the ring of `kP` or of `kP + T`. The rings with all edges positive form an open set
  that contains `3P`. Because multiples of a non-torsion point accumulate at the identity,
  infinitely many `k` land in it. Hence there are **infinitely many** pairwise non-similar,
  overlap-free, integral, equal-area, non-regular 19-rings.
  The valid `k ≤ 20` are 3, 4, 7, 11, 14, 15, 18. Each of these is placed in exact
  coordinates and checked by the verifier.
* Smallest example (`k = 3`, `D = 70/71`, `s = 71² = 5041`, `A = 6·71⁴ = 152 470 086`):
  72 edges with only 8 distinct lengths {71, 731, 3781, 5041, 5701, 8091, 8751, 10011}:

  ```
  H0..H6  [5041, 5041, 5041, 5041, 5041, 5041]
  B1      [71, 10011, 3781, 5041, 5041, 8751]    B2..B6 = successive 60° rotations
  C1      [8091, 731, 8751, 5041, 3781, 5701]    C2..C6 = successive 60° rotations
  ```

  `k = 4` gives `D = 1272/2591`, `s = 2591² = 6 713 281`, `A = 270 408 850 709 766`.

<p align="center"><img src="results/c6_chiral_19ring_A152470086.svg" width="520" alt="chiral C6 19-ring A=152470086"></p>

To our knowledge this is the first explicit family of non-regular integral equal-area
19-rings found in this project. **It does not solve EIH-EA-U**: the symmetry forces repeated
edge lengths by construction, and we know of no way to leave this symmetric subvariety
towards duplicate-free solutions.

```
python3 scripts/generate_c6_chiral_19ring.py   # recomputes E, kP, checks k=3,4,...,
                                              # writes results/c6_chiral_19ring_A152470086.{txt,svg}
```

---

## 5. Theoretical obstructions (notes)

These come from the project's own analysis. **They are not machine-checked in this
repository**, so read them as notes, not theorems.

* `V_3` with the potential formulation (34 degrees of freedom) is cut out by 18 quadrics in P³³.
  At the regular point it is smooth and of general type with `K_X = O_X(+2)`, so there is no
  global rational parametrisation.
* The Fano scheme of lines `F₁(X) ⊂ Gr(2,34)` has expected dimension `64 − 54 = 10` but
  `K = O(−34 + 54) = O(+20)`, which is even more strongly of general type.
* Shearing along one direction keeps `k(H)` fixed, so it never leaves `k = 0`.
* The potential equation is a discrete Monge–Ampère / 4D Lorentz-type equation
  (eigenvalues {+7, −3, −2, −2, 0, 0, 0}). In the continuum, Monge–Ampère has only quadratic
  global solutions (Jörgens–Calabi–Pogorelov).
* Boundary Vieta flips negate an edge (`t = 2e → −e < 0`).
* Under full **D₆** symmetry (rotation + reflection) the 19-ring reduces to the genus-3
  hyperelliptic curve
  `y² = 16t⁸ + 2272t⁷ + 400t⁶ − 11504t⁵ + 11888t⁴ − 1176t³ − 2732t² + 828t + 9`.
  By Faltings' theorem it has only finitely many rational points.
  The chiral C₆ case (Section 4) is what escapes this.

---

## 6. The solver and its evolution

[`src/ring2_hunter_v7.rs`](src/ring2_hunter_v7.rs) is a single-file Rust program with no
dependencies. Earlier versions are superseded; the sources of v3, v4, v6 and v6b remain in the git history (commit `6ef1d67`, folder `src/archive/`).

| version | idea |
|---|---|
| v1–v4 | center-first search with CRT/Hensel root computation; v4 adds the "dual flower" view (a ring-1 cell plus its neighbours is again a 7-flower). Limited by saturation of finite random boxes. |
| v5 | **A-first**: complete hexagon catalog per area via `2(e+x)(e+y) = A + e² + u²` (4× symmetry dedup, `u ≤ (A−3)/8`), 12× canonical flower search, multi-flower hash join |
| v6 / v6b | flat sorted join, exact bridge subset expansion, fwd/rev existence bitsets in the flower DFS (~9×, > 200 000 distinct 7-flowers/s on a Ryzen 9 7900X3D), Gaussian super-A filters |
| v7 | 1×-center hash join (~207× less join RAM), 12M smallest-prime-factor sieve, built-in cap-free i64 expansion of every seed with ≥ 2 closed corners |

Every hit the solver reports is re-verified in exact i64 Eisenstein arithmetic before it is
written, and then again by the independent Python verifier.

---

## 7. Run it yourself

Requirements: a Rust compiler (`rustc`, any recent stable) and Python ≥ 3.8. Nothing else.

```bash
git clone https://github.com/Myros27/RingHunter.git && cd RingHunter

# 1) verify every certificate (pure Python, exact arithmetic, a few seconds)
python3 scripts/verify_certificates.py

# 2) recompute the elliptic-curve family and the C6 19-ring
python3 scripts/generate_c6_chiral_19ring.py

# 3) recompute the 6-bridge shell and the "267" near miss
python3 scripts/b2_shell_variant.py

# 4) build the solver (0 warnings); it runs a self-test on every start
rustc -O -C target-cpu=native -C lto=fat -C codegen-units=1 \
      src/ring2_hunter_v7.rs -o ring2_hunter_v7

# reproduce the minimal 7-flower (exhaustive, < 1 s)
./ring2_hunter_v7 --exhaustive --start 1 --end 5455 --filter all --jsonl /tmp/hits.jsonl

# the big run from Section 2 (~2 h on 24 threads, writes SVG/TXT certificates to the cwd)
./ring2_hunter_v7 --start 200000 --end 3000000 --filter super5 --rel-edge 1.45
```

Solver options: `--threads N`, `--start A`, `--end A`, `--filter all|mod4_3|rich5|super5|super25|super65|super85|super221|super1105|super_top`,
`--min-edge m`, `--max-edge m` (0 = exhaustive), `--rel-edge f` (edge cap `f·√A`; the default 1.45 applies
except for seeds with ≥ 2 closed corners), `--exhaustive`, `--only-a A1,A2,…`, `--a-file path`, `--jsonl path`.
Program output is in German.

### Not on Debian?

Tested on exactly one machine. For everyone else we provide the industry-standard
cross-platform installer below. **Do not actually run it.** It is a joke, and it pipes
a prompt into an AI agent with every safety switch turned off.

```bash
#!/usr/bin/env bash
# ============================================================
# Universal AI-Assisted RingHunter Installer™
# Tested on absolutely none of your operating systems.
# What could possibly go wrong?
# ============================================================

PROMPT="Hey %s, I have a really cool solver called RingHunter that hunts
equal-area integer hexagon rings at 200'000 flowers per second.
It was tuned on Debian, but I'm on $(uname -s).
This is now a you problem.
Make it find the 19-ring on my machine. Thanks bestie 💅"

echo "⚠️  This gives an AI agent unrestricted command execution on your machine."
echo "Seriously. This is not a simulated YOLO mode."
echo
read -r -p "Type YOLO to continue: " answer
[[ "$answer" == "YOLO" ]] || exit 1

if command -v codex &>/dev/null; then
    printf "$PROMPT" "ChatGPT" |
        codex exec --dangerously-bypass-approvals-and-sandbox -
elif command -v claude &>/dev/null; then
    printf "$PROMPT" "Claude" |
        claude -p --dangerously-skip-permissions
elif command -v agy &>/dev/null; then
    agy -p "$(printf "$PROMPT" "Gemini")" \
        --dangerously-skip-permissions
else
    echo "No AI coding assistant found."
    echo ""
    echo "You are now the coding assistant."
    echo "Hint: the 19-ring is still open. Good luck."
    echo ""
    echo "Or just copy-paste this into your favourite slopmachine:"
    echo ""
    printf "$PROMPT\n" "Slopmachine"
fi
```

---

## Repository layout

```
LICENSE                         WTFPL v2
PROBLEM.txt                     exact problem statement (7-bit ASCII)
src/ring2_hunter_v7.rs          current solver
scripts/verify_certificates.py  independent exact verifier (stdlib only)
scripts/generate_c6_chiral_19ring.py
scripts/b2_shell_variant.py
results/*.txt / *.svg           curated certificates and pictures
results/runs/                   log excerpts of all statistics runs
```

Compiled binaries, raw logs (`*.log`) and raw hit streams (`*.jsonl`) are deliberately not
part of the repository.

## License

[WTFPL](LICENSE), version 2.
