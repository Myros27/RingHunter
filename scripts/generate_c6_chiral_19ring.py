#!/usr/bin/env python3
"""
generate_c6_chiral_19ring.py -- an infinite family of non-regular, integral,
equal-area 19-cell rings (V_3) with chiral C6 symmetry.  Condition (U) is NOT
satisfied (the symmetry forces repeated edge lengths).

Pure Python standard library, exact rational arithmetic (fractions.Fraction).

Construction (normalised so that the regular core has side s = 1, A = 6):
  * H0..H6 regular hexagons of side 1.
  * Bridge B1 at axial (1,1), corner C1 at axial (0,2); B_{j+1}, C_{j+1} are the
    images under the 60-degree grid rotation R(q,r) = (q+r,-q), which maps edge
    index i -> i+1.
  * Put D = 1 - T(B1).  Closure, the two shared core edges of B1 and area 6 give
        B1 = (1-D, 1+D, w-D, 1, 1, w),   w = (D^2 + 2D + 4)/4
    The corner C1 shares its edges 2, 3, 4 with B1 (TL), H1 (1) and B2 (BR):
        C1 = (c, w+1-D-c, w, 1, w-D, w+1-c)
    and area 6 is equivalent to the quartic
        8 c^2 = D^4 + 12 D^2 + 8.                                    (*)
  * (*) is birational to the elliptic curve
        E : Y^2 = X^3 + 6X^2 - 8X - 48 = (X+6)(X^2-8)
    via  D = 4(X+6)/Y  and  c = 1 - X D^2 / 8.
  * P = (-4, 4) lies on E.  2P = (3,3) and 3P = (-244/49, -1420/343).  E has
    integral coefficients, so by (generalised) Nagell-Lutz every torsion point
    has integral coordinates; 3P is not integral, hence P has infinite order.
  * (*) is invariant under c -> -c; on E this is translation by the 2-torsion
    point T = (-6, 0).  So for each k we use kP or kP + T, whichever has c > 0.
  * Every multiple kP (or kP+T) with all normalised edge lengths > 0 gives, after
    scaling by the common denominator, an integral ring.  The valid region is open
    and the multiples of a non-torsion point accumulate at the identity, so
    infinitely many k work (k = 3 is the smallest).  Non-overlap is checked
    exactly for every ring that is written out.

Outputs: results/c6_chiral_19ring_A152470086.txt / .svg  (k = 3)
Also verifies k = 4 exactly and lists the valid k up to K_MAX.
"""
import os
import sys
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(HERE, "..", "results")
sys.path.insert(0, HERE)
import verify_certificates as vc  # noqa: E402  (same directory, stdlib only)

K_MAX = 20

# ---------------------------------------------------------------- elliptic curve
A2, A4, A6 = 6, -8, -48          # Y^2 = X^3 + A2 X^2 + A4 X + A6


def on_curve(P):
    X, Y = P
    return Y * Y == X ** 3 + A2 * X * X + A4 * X + A6


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + 2 * A2 * x1 + A4) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - A2 - x1 - x2
    return (x3, -(y1 + lam * (x3 - x1)))


def ring_from_point(P):
    """Normalised (s = 1) edge lists of H, B1, C1 for a point P on E, or None."""
    X, Y = P
    if Y == 0 or X == -6:
        return None
    D = 4 * (X + 6) / Y
    if D < 0:                      # (X,Y) and (X,-Y) give D and -D: same ring up to sign
        D = -D
    c = 1 - X * D * D / 8
    assert 8 * c * c == D ** 4 + 12 * D * D + 8
    w = (D * D + 2 * D + 4) / 4
    B = [1 - D, 1 + D, w - D, F(1), F(1), w]
    C = [c, w + 1 - D - c, w, F(1), w - D, w + 1 - c]
    H = [F(1)] * 6
    return D, H, B, C


# ---------------------------------------------------------------- geometry
NB = vc.NEIGHBOR


def rot_pos(p, k):
    q, r = p
    for _ in range(k % 6):
        q, r = q + r, -q
    return (q, r)


def rot_L(L, k):
    k %= 6
    return L[-k:] + L[:-k] if k else list(L)


def build_cells(H, B, C, scale):
    """Integral cell dict {(q,r): (name, L)} of the C6-symmetric 19-ring."""
    Li = lambda L: [int(x * scale) for x in L]
    cells = {(0, 0): ("H0", Li(H))}
    for j in range(6):
        cells[rot_pos((0, 1), j)] = ("H%d" % (j + 1), Li(H))
        cells[rot_pos((1, 1), j)] = ("B%d" % (j + 1), rot_L(Li(B), j))
        cells[rot_pos((0, 2), j)] = ("C%d" % (j + 1), rot_L(Li(C), j))
    return cells


def place(cells):
    """Place all cells by BFS from H0 at the origin; vertex 0 of each cell."""
    verts = {}

    def poly(v0, L):
        V, cur = [], v0
        for i in range(6):
            V.append(cur)
            cur = (cur[0] + L[i] * vc.EISEN_DIRS[i][0], cur[1] + L[i] * vc.EISEN_DIRS[i][1])
        assert cur == v0
        return V

    verts[(0, 0)] = poly((0, 0), cells[(0, 0)][1])
    queue = [(0, 0)]
    while queue:
        p = queue.pop(0)
        for i, (dq, dr) in enumerate(NB):
            n = (p[0] + dq, p[1] + dr)
            if n not in cells or n in verts:
                continue
            j = (i + 3) % 6
            L = cells[n][1]
            vj = verts[p][(i + 1) % 6]          # neighbour's vertex j
            v0 = vj
            for t in range(j - 1, -1, -1):        # walk back to vertex 0
                v0 = (v0[0] - L[t] * vc.EISEN_DIRS[t][0], v0[1] - L[t] * vc.EISEN_DIRS[t][1])
            verts[n] = poly(v0, L)
            queue.append(n)
    return verts


def write_certificate(path, cells, verts, A, k, D, distinct):
    present = set(cells)
    order = sorted(cells, key=lambda p: ({"H": 0, "B": 1, "C": 2}[cells[p][0][0]], int(cells[p][0][1:])))
    lines = ["# EIH-EA-U certificate: chiral C6 19-ring from k*P on E: Y^2=(X+6)(X^2-8), P=(-4,4)",
             "# k=%d D=%s  (condition U intentionally NOT satisfied: uniqueness=relaxed)" % (k, D),
             "pieces=%d closed_corners=6 overlapping_flowers=7 unique_edges=72 area_A=%d "
             "distinct_lengths=%d uniqueness=relaxed" % (len(cells), A, distinct)]
    for p in order:
        name, L = cells[p]
        V = verts[p]
        lines.append("%s q=%d r=%d kind=%s L=[%s] eisenstein_verts=[%s]" % (
            name, p[0], p[1], vc.expected_kind(p, present), ",".join(map(str, L)),
            ";".join("(%d,%d)" % v for v in V)))
    with open(path, "w", encoding="ascii") as fh:
        fh.write("\n".join(lines) + "\n")


def write_svg(path, cells, verts, A, k):
    # Eisenstein (a,b) -> cartesian (a + b/2, b*sqrt(3)/2); y flipped for SVG.
    S3 = 3 ** 0.5
    pts = {p: [(a + b / 2.0, -b * S3 / 2.0) for (a, b) in V] for p, V in verts.items()}
    xs = [x for P in pts.values() for x, _ in P]
    ys = [y for P in pts.values() for _, y in P]
    span = max(max(xs) - min(xs), max(ys) - min(ys))
    pad = 0.06 * span
    x0, y0 = min(xs) - pad, min(ys) - pad
    w, h = max(xs) - min(xs) + 2 * pad, max(ys) - min(ys) + 2 * pad + 0.08 * span
    sw = span / 900.0
    fill = {"H": "#38bdf8", "B": "#a78bfa", "C": "#f472b6"}
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="%.2f %.2f %.2f %.2f" style="background:#0b1120">'
           % (x0, y0, w, h),
           '<style>.lbl{font-family:monospace;font-weight:700;fill:#f8fafc;stroke:#080d19;paint-order:stroke;'
           'text-anchor:middle;dominant-baseline:central}</style>']
    for p, P in pts.items():
        name = cells[p][0]
        out.append('<polygon points="%s" fill="%s" fill-opacity="0.35" stroke="#e2e8f0" stroke-width="%.2f" '
                   'stroke-linejoin="round"/>' % (" ".join("%.2f,%.2f" % q for q in P), fill[name[0]], 2.2 * sw))
    for p, P in pts.items():
        cx = sum(x for x, _ in P) / 6.0
        cy = sum(y for _, y in P) / 6.0
        out.append('<text class="lbl" x="%.2f" y="%.2f" font-size="%.2f" stroke-width="%.2f">%s</text>'
                   % (cx, cy, 28 * sw, 4 * sw, cells[p][0]))
    out.append('<text class="lbl" x="%.2f" y="%.2f" font-size="%.2f" stroke-width="%.2f">'
               'chiral C6 19-ring, k=%d, A=%d, equal area, 0 overlaps (U relaxed)</text>'
               % (x0 + w / 2, y0 + h - 0.05 * span, 24 * sw, 3 * sw, k, A))
    out.append("</svg>")
    with open(path, "w", encoding="ascii") as fh:
        fh.write("\n".join(out) + "\n")


def lcm(a, b):
    return a * b // gcd(a, b)


def realise(k, P):
    res = ring_from_point(P)
    if res is None:
        return None
    D, H, B, C = res
    if min(B + C) <= 0:
        return None
    scale = 1
    for x in B + C:
        scale = lcm(scale, x.denominator)
    cells = build_cells(H, B, C, scale)
    verts = place(cells)
    return dict(k=k, D=D, scale=scale, A=6 * scale * scale, cells=cells, verts=verts)


def check_ring(ring, tmpdir):
    path = os.path.join(tmpdir, "_tmp_k%d.txt" % ring["k"])
    distinct = len({ln for (_, L) in ring["cells"].values() for ln in L})
    write_certificate(path, ring["cells"], ring["verts"], ring["A"], ring["k"], ring["D"], distinct)
    errs, summary = vc.verify(path)
    os.remove(path)
    return errs, summary


def main():
    P = (F(-4), F(4))
    assert on_curve(P)
    multiples, Q = {}, None
    for k in range(1, K_MAX + 1):
        Q = add(Q, P)
        assert Q is not None and on_curve(Q)
        multiples[k] = Q
    assert multiples[2] == (F(3), F(3)), multiples[2]
    assert multiples[3] == (F(-244, 49), F(-1420, 343)), multiples[3]
    nonint = multiples[3][0].denominator != 1 or multiples[3][1].denominator != 1
    assert nonint
    print("E: Y^2 = (X+6)(X^2-8),  P = (-4,4)")
    print("  2P = (%s, %s)" % multiples[2])
    print("  3P = (%s, %s)  -> not integral => P is non-torsion (Nagell-Lutz), infinite order" % multiples[3])

    os.makedirs(RESULTS, exist_ok=True)
    valid = []
    T = (F(-6), F(0))
    assert on_curve(T) and add(T, T) is None
    for k, Q in multiples.items():
        ring = realise(k, Q)
        used = "kP"
        if ring is None:
            ring, used = realise(k, add(Q, T)), "kP+T"
        if ring is None:
            continue
        errs, summary = check_ring(ring, RESULTS)
        tag = "PASS" if not errs else "FAIL"
        digits = len(str(ring["scale"]))
        print("  k=%2d %-5s D=%s  s=%s (%d digits)  %s" % (
            k, used, ring["D"] if digits < 12 else "%.6f" % float(ring["D"]),
            ring["scale"] if digits < 12 else "...", digits, tag))
        if errs:
            for e in errs[:10]:
                print("       - " + e)
            sys.exit(1)
        valid.append(ring)
    print("valid k <= %d: %s" % (K_MAX, [r["k"] for r in valid]))

    by_k = {r["k"]: r for r in valid}
    assert 3 in by_k and 4 in by_k, "k=3 and k=4 are expected to be valid"
    r3 = by_k[3]
    assert r3["D"] == F(70, 71) and r3["scale"] == 5041 and r3["A"] == 152470086 == 6 * 71 ** 4
    cells = r3["cells"]
    assert cells[(1, 1)][1] == [71, 10011, 3781, 5041, 5041, 8751]
    assert cells[(0, 2)][1] == [8091, 731, 8751, 5041, 3781, 5701]
    distinct = sorted({ln for (_, L) in cells.values() for ln in L})
    print("k=3: A = %d = 6*71^4, distinct edge lengths %s" % (r3["A"], distinct))
    print("k=4: s = %d, A = %d" % (by_k[4]["scale"], by_k[4]["A"]))

    base = os.path.join(RESULTS, "c6_chiral_19ring_A%d" % r3["A"])
    write_certificate(base + ".txt", cells, r3["verts"], r3["A"], 3, r3["D"], len(distinct))
    write_svg(base + ".svg", cells, r3["verts"], r3["A"], 3)
    errs, summary = vc.verify(base + ".txt")
    print("%s  %s  %s" % ("PASS" if not errs else "FAIL", os.path.basename(base + ".txt"), summary))
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
