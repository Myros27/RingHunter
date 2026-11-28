# Archived solver versions

Development history, kept for reference. All of them compile with `rustc -O` and 0 warnings
(checked with rustc 1.97.1). Only `../ring2_hunter_v7.rs` is maintained.

| file | approach |
|---|---|
| `ring2_hunter_v3.rs` | v3.1: center-first search, early ring-1 bridge / closed-corner propagation, cyclic bridge compatibility graph, CRT/Hensel root computation |
| `ring2_hunter_v4.rs` | "dual flower": a ring-1 cell together with its six neighbours is itself a 7-flower; close a second overlapping flower in all 6 rotations |
| `ring2_hunter_v6.rs` | A-first exhaustive hexagon catalog, flat sorted multi-flower join, exact alternative-bridge expansion, Gaussian "super-A" filter |
| `ring2_hunter_v6b.rs` | v6 + forward/reverse existence bitsets in the flower DFS (~9x faster) |

The original v5 source (the first A-first version) was not preserved: the file
`ring2_hunter_v5.rs` in the working folder had been overwritten by the v6 source, which is
archived here under its real name `ring2_hunter_v6.rs`. The certificates `v5_*` in
`../../results/` were produced by the lost v5 binary; they are verified independently
by `scripts/verify_certificates.py`, so their validity does not depend on that source.
