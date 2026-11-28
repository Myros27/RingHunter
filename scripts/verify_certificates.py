#!/usr/bin/env python3
"""
verify_certificates.py -- independent exact verifier for EIH-EA-U certificates.

Pure Python standard library, exact integer arithmetic only (no floats).
Usage:
    python3 scripts/verify_certificates.py            # all results/*.txt
    python3 scripts/verify_certificates.py FILE ...   # selected files

Certificate format (one header line, one line per cell):
    pieces=.. closed_corners=.. overlapping_flowers=.. unique_edges=.. area_A=.. [uniqueness=strict|relaxed]
    <name> q=<q> r=<r> kind=<kind> L=[T,TR,BR,B,BL,TL] eisenstein_verts=[(a,b);...]

Coordinates (a,b) mean a*u0 + b*u1 with |u0|=|u1|=1 and angle(u0,u1)=60 deg.
Edge i of a cell runs from vertex i to vertex i+1 in direction EISEN_DIRS[i];
edge i is shared with the neighbouring cell at axial offset NEIGHBOR[i],
where it is that cell's edge (i+3) mod 6.

Checks per certificate:
  C  closure  T-B = BR-TL = BL-TR = k, all lengths >= 1, vertex walk closes
  G  geometry stated vertices equal the walk of L from vertex 0
  A  area     shoelace |sum det| == (T+TR+TL)^2-TR^2-TL^2-B^2 == area_A for every cell
              (real area = sqrt(3)/4 * A)
  S  tiling   cells lie in V_3 (hex distance <= 2), cells pairwise distinct, H0 at (0,0),
              adjacency graph connected, every pair of grid neighbours shares exactly
              its edge (i, i+3) with identical endpoints, and no two edges of different
              cells overlap collinearly unless they are that identical shared edge
              (edge-to-edge, no T-junctions)
  E  overlap  exact integer separating-axis test: no two cells overlap with positive area
  U  unique   all geometric edges (canonical endpoint pairs) have pairwise distinct lengths
              (for uniqueness=relaxed this is reported but not required)
  H  header   pieces, closed_corners, overlapping_flowers, unique_edges and cell kinds
              agree with what is recomputed from the cells
"""
import glob
import os
import re
import sys
from itertools import combinations

EISEN_DIRS = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
NEIGHBOR = [(0, 1), (1, 0), (1, -1), (0, -1), (-1, 0), (-1, 1)]
CORNERS = [(2 * q, 2 * r) for (q, r) in NEIGHBOR]


def hexdist(q, r):
    return max(abs(q), abs(r), abs(q + r))


def parse(path):
    header, cells = None, []
    cell_re = re.compile(
        r"^(\S+)\s+q=(-?\d+)\s+r=(-?\d+)\s+kind=(\S+)\s+L=\[([^\]]*)\]\s+eisenstein_verts=\[([^\]]*)\]\s*$")
    with open(path, encoding="ascii") as fh:
        for raw in fh:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if header is None and line.startswith("pieces="):
                header = dict(kv.split("=", 1) for kv in line.split())
                continue
            m = cell_re.match(line)
            if not m:
                raise ValueError("unparsable line: %r" % line)
            name, q, r, kind, ls, vs = m.groups()
            L = [int(x) for x in ls.split(",")]
            verts = [tuple(int(t) for t in p.strip("() ").split(",")) for p in vs.split(";")]
            cells.append(dict(name=name, q=int(q), r=int(r), kind=kind, L=L, V=verts))
    if header is None:
        raise ValueError("missing header line")
    return header, cells


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def shoelace(V):
    return sum(det(V[i], V[(i + 1) % len(V)]) for i in range(len(V)))


def formula_area(L):
    T, TR, BR, B, BL, TL = L
    return (T + TR + TL) ** 2 - TR ** 2 - TL ** 2 - B ** 2


def edges_of(cell):
    V = cell["V"]
    return [(V[i], V[(i + 1) % 6], cell["L"][i], i) for i in range(6)]


def canon(p, q):
    return (p, q) if p <= q else (q, p)


def collinear_overlap(e, f):
    """True if segments e and f are collinear and overlap with positive length."""
    (p1, p2), (q1, q2) = e, f
    d = (p2[0] - p1[0], p2[1] - p1[1])
    if det(d, (q1[0] - p1[0], q1[1] - p1[1])) != 0 or det(d, (q2[0] - p1[0], q2[1] - p1[1])) != 0:
        return False
    def t(p):
        return (p[0] - p1[0]) * d[0] + (p[1] - p1[1]) * d[1]
    lo1, hi1 = sorted((t(p1), t(p2)))
    lo2, hi2 = sorted((t(q1), t(q2)))
    return min(hi1, hi2) > max(lo1, lo2)


def interiors_overlap(P, Q):
    """Exact SAT for convex polygons with integer vertices (affine-invariant)."""
    for poly in (P, Q):
        n = len(poly)
        for i in range(n):
            a, b = poly[i], poly[(i + 1) % n]
            nrm = (b[1] - a[1], a[0] - b[0])
            pp = [x * nrm[0] + y * nrm[1] for (x, y) in P]
            qq = [x * nrm[0] + y * nrm[1] for (x, y) in Q]
            if min(max(pp), max(qq)) <= max(min(pp), min(qq)):
                return False
    return True


def expected_kind(pos, present):
    q, r = pos
    if pos == (0, 0):
        return "center"
    if hexdist(q, r) == 1:
        return "ring1"
    if pos in CORNERS:
        nb = [(q + dq, r + dr) for dq, dr in NEIGHBOR]
        bridges = [p for p in nb if hexdist(*p) == 2 and p in present]
        return {0: "iso_corner", 1: "open_corner", 2: "closed_corner"}[len(bridges)]
    return "bridge"


def verify(path):
    header, cells = parse(path)
    errs, notes = [], []
    strict = header.get("uniqueness", "strict") == "strict"
    A = int(header["area_A"])
    pos = {}
    for c in cells:
        p = (c["q"], c["r"])
        if p in pos:
            errs.append("duplicate cell position %s" % (p,))
        pos[p] = c
        L, V = c["L"], c["V"]
        if len(L) != 6 or len(V) != 6:
            errs.append("%s: need 6 lengths and 6 vertices" % c["name"]); continue
        if min(L) < 1:
            errs.append("%s: non-positive edge length" % c["name"])
        T, TR, BR, B, BL, TL = L
        if not (T - B == BR - TL == BL - TR):
            errs.append("%s: closure violated" % c["name"])
        cur = V[0]
        for i in range(6):
            nxt = (cur[0] + L[i] * EISEN_DIRS[i][0], cur[1] + L[i] * EISEN_DIRS[i][1])
            if i < 5 and nxt != V[i + 1]:
                errs.append("%s: vertex %d does not match L walk" % (c["name"], i + 1))
            cur = nxt
        if cur != V[0]:
            errs.append("%s: vertex walk does not close" % c["name"])
        sh = shoelace(V)
        if sh <= 0:
            errs.append("%s: not counter-clockwise / degenerate" % c["name"])
        if sh != formula_area(L) or sh != A:
            errs.append("%s: area mismatch shoelace=%d formula=%d header=%d" % (c["name"], sh, formula_area(L), A))
        if hexdist(*p) > 2:
            errs.append("%s: outside V_3" % c["name"])
    if (0, 0) not in pos:
        errs.append("no center cell H0 at (0,0)")

    # connectivity of the cell set in the hexagonal grid
    seen, stack = set(), [next(iter(pos))] if pos else []
    while stack:
        p = stack.pop()
        if p in seen:
            continue
        seen.add(p)
        stack.extend((p[0] + dq, p[1] + dr) for dq, dr in NEIGHBOR if (p[0] + dq, p[1] + dr) in pos)
    if len(seen) != len(pos):
        errs.append("cell set is not connected")

    # shared edges of grid neighbours
    shared = set()
    for p, c in pos.items():
        for i, (dq, dr) in enumerate(NEIGHBOR):
            nb = pos.get((p[0] + dq, p[1] + dr))
            if nb is None:
                continue
            j = (i + 3) % 6
            e1 = canon(c["V"][i], c["V"][(i + 1) % 6])
            e2 = canon(nb["V"][j], nb["V"][(j + 1) % 6])
            if e1 != e2 or c["L"][i] != nb["L"][j]:
                errs.append("%s/%s: shared edge mismatch" % (c["name"], nb["name"]))
            shared.add(e1)

    # edge-to-edge: no partial collinear overlaps between different cells
    all_edges = [(canon(a, b), ln, c["name"]) for c in cells for (a, b, ln, _) in edges_of(c)]
    for (e, _, n1), (f, _, n2) in combinations(all_edges, 2):
        if n1 == n2:
            continue
        if collinear_overlap(e, f) and not (e == f and e in shared):
            errs.append("%s/%s: collinear edge overlap that is not a shared edge" % (n1, n2))

    # overlap (E)
    overlaps = 0
    for c1, c2 in combinations(cells, 2):
        if interiors_overlap(c1["V"], c2["V"]):
            overlaps += 1
            errs.append("%s/%s: interiors overlap" % (c1["name"], c2["name"]))

    # uniqueness (U)
    geo = {}
    for e, ln, _ in all_edges:
        geo[e] = ln
    lengths = list(geo.values())
    n_distinct = len(set(lengths))
    if strict and n_distinct != len(lengths):
        errs.append("U violated: %d edges but only %d distinct lengths" % (len(lengths), n_distinct))

    # header / kinds
    present = set(pos)
    for p, c in pos.items():
        ek = expected_kind(p, present)
        if c["kind"] != ek:
            errs.append("%s: kind=%s but recomputed %s" % (c["name"], c["kind"], ek))
    closed = sum(1 for p in pos if expected_kind(p, present) == "closed_corner")
    flowers = sum(1 for p in pos if all((p[0] + dq, p[1] + dr) in pos for dq, dr in NEIGHBOR))
    checks = [("pieces", len(cells)), ("closed_corners", closed),
              ("overlapping_flowers", flowers), ("unique_edges", len(geo))]
    for key, val in checks:
        if key in header and int(header[key]) != val:
            errs.append("header %s=%s but recomputed %d" % (key, header[key], val))
    if "distinct_lengths" in header and int(header["distinct_lengths"]) != n_distinct:
        errs.append("header distinct_lengths=%s but recomputed %d" % (header["distinct_lengths"], n_distinct))

    summary = ("cells=%d A=%d closed=%d flowers=%d edges=%d distinct_lengths=%d max_edge=%d overlaps=%d U=%s"
               % (len(cells), A, closed, flowers, len(geo), n_distinct, max(lengths), overlaps,
                  "yes" if n_distinct == len(lengths) else ("NO (relaxed)" if not strict else "NO")))
    return errs, summary


def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    files = argv[1:] or sorted(glob.glob(os.path.join(here, "..", "results", "*.txt")))
    files = [f for f in files if open(f, encoding="ascii").read(4096).find("pieces=") >= 0]
    if not files:
        print("no certificates found"); return 1
    failed = 0
    for f in files:
        try:
            errs, summary = verify(f)
        except Exception as exc:  # malformed file counts as failure
            errs, summary = ["parse error: %s" % exc], ""
        status = "PASS" if not errs else "FAIL"
        failed += bool(errs)
        print("%s  %-48s %s" % (status, os.path.basename(f), summary))
        for e in errs[:20]:
            print("      - " + e)
    print("\n%d/%d certificates PASS" % (len(files) - failed, len(files)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
