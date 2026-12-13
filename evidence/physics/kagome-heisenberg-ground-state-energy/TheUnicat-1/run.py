"""Certified lower bound on the ground-state energy per site e0 of the spin-1/2 Heisenberg antiferromagnet
H = sum_<ij> S_i.S_j on the kagome lattice. Prints [a, b] in exact rationals with a <= e0 <= b.

Lower end (numpy only; the certificate data are embedded below, zlib + base64 of JSON):
  The data give one 18-site cluster ("rep piece", in the 24-site hexagon-centred ball), integer coefficients of its
  terms in the basis P + P^T of symmetrized site permutations (so each term is an exact SU(2)-invariant integer
  matrix), a mirror map of the piece and six site maps (lattice symmetries) onto the six pieces. run.py rebuilds
  the terms: mirror pairs by relabeling (self-mirrored terms as M + mirror(M)), the six pieces by relabeling, and
  then, for every translation class, the exact rounding residual spread equally over that class's terms (common
  denominator Den). Let h_j be the sum of piece j's terms. Whatever the data, the checks below are what prove the
  bound:
  (1) every rep term is symmetric and commutes exactly with the total spin of its sites (SU(2)-invariant);
  (2) the terms of all six pieces together, grouped by translation class (each term's matrix re-expressed in sorted
      site order and moved to the class's canonical position), sum exactly to S.S on each of the 6 bond classes of
      a unit cell and to 0 on every other class (exact integers). So the translation sum of all terms is H, and for
      every translation-invariant state rho, energy per cell = sum_j tr(rho h_j) >= sum_j lambda_min(h_j); the same
      bound holds for e0 per cell;
  (3) the rep piece's term set is invariant under the given mirror map, so h_rep commutes with the mirror and with
      the global spin flip; with SU(2) invariance, lambda_min(h_rep) is attained in S^z = 0, which splits into
      the four sectors chi of {1, mirror, flip, mirror*flip};
  (4) on each sector, with the unnormalized symmetric basis v_o = sum_g chi(g) e_{g x_o},
      B = V^T (Den h_rep - E_num) V has exact integer entries (< 2^52) and a floating-point Cholesky factorization
      R^T R of B succeeds (blocked, right-looking: LAPACK Cholesky of the diagonal blocks, plain forward substitution
      for the panels, conventional matrix products for the updates; every entry of R is the standard inner-product
      formula evaluated in some order); by the backward error bound for Cholesky (Higham, Accuracy and Stability, Thm 10.3)
      lambda_min(B) >= -gamma_{N+1} sum_ij r_ij^2, and V^T V is diagonal with entries >= 4, so
      lambda_min(Den h_rep - E_num) >= -margin on that sector, margin = gamma sum r^2 / 4.
  Relabeled pieces have the same spectrum, so e0 per cell >= 6 (E_num - margin) / Den, and per site a = that / 3.
Upper end: b = -3/8, the exact energy per site of singlets on a perfect dimer covering (an explicit product state).
"""
import json
import math
import sys
import time
from fractions import Fraction

import numpy as np

U = 2.0 ** -53
A1, A2 = (2.0, 0.0), (1.0, math.sqrt(3.0))
BASIS = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3.0) / 2)]


def position(s):
    i, j, a = s
    return (i * A1[0] + j * A2[0] + BASIS[a][0], i * A1[1] + j * A2[1] + BASIS[a][1])


def bond_classes():
    """The 6 bond classes of one unit cell, as canonical site pairs."""
    out = set()
    for a in range(3):
        x, y = position((0, 0, a))
        for di in range(-2, 3):
            for dj in range(-2, 3):
                for b in range(3):
                    u, v = position((di, dj, b))
                    if abs(math.hypot(u - x, v - y) - 1) < 1e-9:
                        out.add(canonical(((0, 0, a), (di, dj, b))))
    assert len(out) == 6
    return out


def canonical(sites):
    sites = sorted(sites)
    i0 = min(s[0] for s in sites)
    j0 = min(s[1] for s in sites if s[0] == i0)
    return tuple(sorted((s[0] - i0, s[1] - j0, s[2]) for s in sites))


def canonical_key(string):
    sites = sorted(s for s, _ in string)
    i0, j0 = sites[0][0], sites[0][1]
    return tuple(sorted(((s[0] - i0, s[1] - j0, s[2]), lab) for s, lab in string))


def dense(k, entries):
    M = np.zeros((2 ** k, 2 ** k), dtype=np.int64)
    for a, b, v in entries:
        M[a, b] = v
    return M


def local_expansion(sites, M, kmax, out):
    """Add 2^kmax times the {I,Z,+,-} coefficients of M (on sites) into out (exact integers)."""
    k = len(sites)
    T = M.reshape([2] * (2 * k)).transpose([a for q in range(k) for a in (q, k + q)]).reshape([4] * k)
    W = np.array([[1, 0, 0, 1], [1, 0, 0, -1], [0, 2, 0, 0], [0, 0, 2, 0]], dtype=np.int64)
    for q in range(k):
        T = np.moveaxis(np.tensordot(W, T, axes=([1], [q])), 0, q)
    names = "IZ+-"
    f = 2 ** (kmax - k)  # coefficient = T / 2^k; scaled by 2^kmax
    for lab in zip(*np.nonzero(T)):
        string = [(s, names[l]) for s, l in zip(sites, lab) if l != 0]
        key = canonical_key(string) if string else ()
        out[key] = out.get(key, 0) + int(T[lab]) * f


def su2_ok(k, M):
    d = 2 ** k
    x = np.arange(d)
    Sz = np.diag(np.array([sum(1 - 2 * ((v >> (k - 1 - q)) & 1) for q in range(k)) for v in x], dtype=np.int64))
    Sp = np.zeros((d, d), dtype=np.int64)
    for v in x:
        for q in range(k):
            if (v >> (k - 1 - q)) & 1:
                Sp[v ^ (1 << (k - 1 - q)), v] += 1
    return not (M @ Sz - Sz @ M).any() and not (M @ Sp - Sp @ M).any()


def cholesky_inplace(A, nb=256):
    """Upper Cholesky factor R (A = R^T R) overwriting the upper triangle of A (the strict lower triangle is left as
    is and never read). numpy only, no n x n temporaries: the trailing update goes in column blocks and touches only
    the upper triangle. Raises np.linalg.LinAlgError if a pivot block is not positive definite."""
    n = A.shape[0]
    for j in range(0, n, nb):
        e = min(j + nb, n)
        D_ = A[j:e, j:e]
        D_ = np.triu(D_) + np.triu(D_, 1).T              # symmetric pivot block from its upper triangle
        Rjj = np.linalg.cholesky(D_).T                   # upper
        A[j:e, j:e] = Rjj
        if e < n:
            # forward substitution with the lower triangular Rjj^T, row by row (vectorized over columns): plain
            # substitution, as in the standard algorithm, so Higham's componentwise bound applies
            Pn = A[j:e, e:]
            L_ = Rjj.T
            for i in range(e - j):
                if i:
                    Pn[i] -= L_[i, :i] @ Pn[:i]
                Pn[i] /= L_[i, i]
            P = Pn
            for c in range(e, n, nb):
                w = min(c + nb, n)
                # upper triangle rows e..w of columns c..w
                A[e:w, c:w] -= P[:, :w - e].T @ P[:, c - e:w - e]


def upper_sumsq(A, nb=256):
    """sum of r_ij^2 over the upper triangle (the Cholesky factor), in row blocks."""
    n, t = A.shape[0], 0.0
    for r in range(0, n, nb):
        w = min(r + nb, n)
        blk = np.triu(A[r:w, r:], 0)
        t += float(np.einsum("ij,ij->", blk, blk))
    return t


DATA = (
    "eNrMvcuOLLuSnP0ue7wS4P2i8f8WBw1BgxYgQIIap/sfCXp3kbTPmJFZtTUWunHWrqq8RARJv5ibm/+vv/6/9Nd/+ivnWkvJ6a8/"
    "f/3zX//tP//7f/uPf/33v/7TP/7xin/W//3Ln3+EP+v/+Nc/p/Nv5Pd+XTy/j39e+sP5j+j/0J8Cfwn8IfB7v8Nv0OuT35jOG//l"
    "z1//47/985//85/r+sKf9qf+KX/yn7TfVP/E8ifmP3H9tH4Mf+af8af/iev/237bf/m3c1P/b97VP+7V/PjMv7u8ex9fH/b3V/F9"
    "Q+uv/qR0L+99mfuqPq7m8zP/7urCr3f899fwdTcvv+P1fsvHZeqywv3056f+3dXd2/hxy397Hd839Ir3Tl+PC3xcqS7sfUG/7aXv"
    "C/SH/rzrv72QH/f0c19+X6v21+ML/m/b/XvX/Lzx/8uVfN7VLzvz81L3ef63f/3n/1gn83/9lfbxvLts/ynzm7t0n9eX9KpyX/Un"
    "cx/5/Q5+t/72fvf53f6v/P4kfrdfpwvMfM/5zdl3f9XHN/0pXuZtgt7fe3+/XvG8Cn6//7s8r+n+fr8+8t/lXvf57X24/l79d3ne"
    "x/29v5e74vf7v8vzHu/v9+sD/13uc8j6hvvf/szzav673GfJMzqv59PZAHr9eXrt4+n9qff55W3Gn0/z8bf1us+ne/+2f6qfT/vx"
    "t/2+dH+qj3U5f7krEB/Xknjtx0o9/va+Flbu/m3/VD9X8vG3/b54f6qPNS/6xsdP728477o/1cceYk/wPr6Nu+XbPnfMeaV/qp87"
    "6PE339/dUfdv72d9d9jjb37W+qk+9uL7Wd/dyPsSr/3YnY+/va9l/1Qf+1i7qz5+qp97+fG3/Snh/lQfu77o+x8/vb/vvOv+VB+n"
    "KPs5PX6qn6fk8bf3c9FVvs+TTk59/FQf56veE6Zr9vuKV/Dxk6+az7g/1Yedqw/LcU/q+RT/VD9P7uNv3rt+0u8zXvTOx0/1cebr"
    "dQG6B7+P12E1eN356b5rO6z//eev/5Bf+Md62T/Ofv6v/+W///u//vnHX68Wx4grWI0p95b/+pfzUf84d/R+TUkjnNeMWptf0/+M"
    "x2tGaa3v17SZ833NihxjfH5SqzPvV+W8vve+ah358nhVjCWEul6W1vfGcF+2b+1x4X1dy7nwGvP7oubHB+VU4vmgVkZ6XtV6Bv/x"
    "z/9fn1RnKuei4ijFLwpf3xbKPN+Wwpx+Tfr4trae5XkEeT3L6tfU813vF9VRo76szX6vKJ7A+nHhNY79oFIOud3Hebbdvew8Yj2X"
    "1Fu6XzdXtP7xdS3xdel9b7GtUP79SaP1tRjrRT3Xri/L2L/3i1Lv+wGkvUv+/LW3Q60z+MXrSXx+cR51v+61nvz6J+fz8NZNTb/j"
    "3PLzMmIZLZy3jDwr3/FKrYb3FZU/j6cU1047Lyn9/LuWb7/leQ/pD2v93qd5P45X7KWef0c8VxZKTX5TPZnP4wDE0PZNvMqce31n"
    "jem8N6f3A9jW7bkZZt1PdF1a09ek8/Bqvvd/jMHjylLU/abzxvX8zjviPin3O8Kf741S2rmddQbOAQ3t7ORXLD3E56U916aGee6m"
    "6p9yVqj39/ecS3vu/nXw99f0pGcWx/63hZK+rqw/3lPnufMUZDrCOAf/Fes+kXd5zha7z7n2oOfcu64wyjS1eVd0fG20cq5lTt1T"
    "Tj3yLbE+d1r6vKEc4jFDo+/HlZbx2v807Ahb7bED1qqwxeJ5vi2XpK+Nn1vtaezSsgMyUHtFy7n/OtL43GeP+9cpeeVazvtCCtpn"
    "pfX7NfnzDKSgvV9rPI87a0PM1u6tzB9nIPaznPn87/mfFuf7YKbv/T+CtuQ83xFDSF0P+XFoyBgeT1iPtqZ0nsFepR5C8euX93ie"
    "l1jreUq9FZmA2vWgay5fm+xhuUs9bqL1dP83VrufwqH8MojzPLDWwt5qfRwf8mqj7FtabifoKZ7lfY05ytn3B89Zx3+/M+O4is/w"
    "59bqeeo8nT1ce9YX1LOWJZ/vedWk01HqsfI9H+eyLEro5/tSv7fAmf84XOs4Fj2nGXWlyzqfTZNqTQPjdAzIlHFMffTz+7Qs3nkA"
    "tfPGFsbzeeUvD3peNs6jzedpv1rQSV5fvj85TnbpWcB1g+d75tnLeZ/+x8NqXxsxl2McxtlQy3oV7bNzC+vHwFmuGKpyztyx3DGf"
    "gx9bD1+PKn1YyDZ1OcdVvqaeVuk6Na0cR9PycSTrVs9hWKujXTHL+apUUvZ3kJA8d1Saxzas537uXzsotnPxTSelrHs5H3j2xNpd"
    "xyDkcE5IKvPeAZbqY7GXV9OmHOdD5Ff7WdxXzedKR2znYayjeW5grEhE+1ffG3sczzv4NgjLbJ4nXuqJg1oKZ2Hz/tASm7ZsjPIX"
    "8/y6TgVW8ZjodczvoTur/GlAcptBO2foM05MsqzpWZTadXLDOJ+8ntXQFl4Ri766sdtzbZ8L8VjoLv/Z/VLtVfa4nEI+Zn55GcWW"
    "STv0GLdZqz9ZHubjAXHadqR1PuCY8h51tJfpPNFQK3r22JBlgYcuXmZppp+r/IwxYsTv74sbOmI9dkURwcZdAc75wmUrGltN79yP"
    "8T6dcwdfXnycz16uTE+KQEPhaK0KP7qO+jj3Ns61r4hk/620+fnwP+zEOMYxd53KpJUt4Zi5qZir5uMLXv346lJOULWs5Tl7reSf"
    "z+d5jpucY2Vrt3H+HSkQkwSOQFdAN4a27Q5WtMuagou5TS7fFAwEvKOWfr4mKZRcV3reU8vx5OsZnYOhsxfXNe87aFNXlOrZgSPU"
    "8H5O/cv/jPOBs5zHy+FZOyizhApoZzle4TW69ltJXUFqOouzI//3YftloZPs1zKrSQZaRkjvXsGUDl9NWNvjaXeecZ5fO8Ypf6z1"
    "l6vWSox8sp3XWb86zwNrstWxNuxPksmSHdfdptg/TEX8Dk7O3k/pBBtdVmYqicCYJUIDHeOgoORY2pV8vtf2K7pcjyVmHvexdiMe"
    "rzOadq4Clai4o46uY6HtoNcst1zfj+U7El2ffwz6iveOz1kHX9YnyTOmXPCbWZZhGdTj8Nb6KrcMOeq8vXdQ/fNL9Lp837nn5Qr1"
    "uUTNMh2ygyu9JJI6IcwK8slzdDJjqPHbI3zErk3Oqegx5BMA6QaiYpZlYuUQ4lmctbn2bxWOL2v37Q0eC9GiYtXlreQOejh7Lq5c"
    "QWajn2telrQ7wSeJUh4W5ZeX2wrj0yTVR76qd+dadeOROPn521cfLLd+PcoxjaOfPbU+vX87hccz2mm31rfrkc6zv5c3OKtbxnmC"
    "azfrzGL7hjz0OiDyTw+7d4DJT2giteMSZdOyHIz+WevY9VN+/LZl5TVdO3zeNZ4PO3E/fGpVE2kKYV07G4ffLq9S2sevmz5Zccf7"
    "C+KP49ZkkdcHlRNwy2qu/ORY1krekuY1pvns3rMC69ydkD6+w4r+48Ct7FvZ7zpA8mVpmYuoaLdqbdZqKJeS1VupGMY6zmPLm2Kx"
    "HT+TaHwEkvkDOci6kbMJe5AVWl70LLNc5VrXJm9TdJuKLl46lLW/gwDQwCcAoL1HxDaPt4o5EnkEe7NjbTNYlCIYLXZ421Vy0U+o"
    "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"
    "xP/9P6cellI="
)


def perm_matrix_int(k, perm):
    """Integer operator on k qubits sending |x_0..x_{k-1}> to |x_perm^{-1}(0)..>."""
    d = 2 ** k
    M = np.zeros((d, d), dtype=np.int64)
    for x in range(d):
        bits = [(x >> (k - 1 - q)) & 1 for q in range(k)]
        nb = [0] * k
        for q in range(k):
            nb[perm[q]] = bits[q]
        y = 0
        for bb in nb:
            y = 2 * y + bb
        M[y, x] = 1
    return M


def relabel(M, sigma):
    """Operator M on ordered sites t, re-expressed on the ordering t' with t[i] = t'[sigma[i]]."""
    k = len(sigma)
    a = np.arange(2 ** k)
    bp = np.zeros_like(a)
    for i in range(k):
        bp |= ((a >> (k - 1 - i)) & 1) << (k - 1 - sigma[i])
    out = np.zeros_like(M)
    out[bp[:, None], bp[None, :]] = M
    return out


def sorted_form(sites, M):
    order = sorted(range(len(sites)), key=lambda i: sites[i])
    st = [sites[i] for i in order]
    return tuple(st), relabel(M, [st.index(s) for s in sites])


def build(data):
    """The rep piece's terms (lattice sites, integer matrix) over the common denominator Den, and Den."""
    rep_sites = [tuple(s) for s in data["rep_sites"]]
    mu = {rep_sites[q]: rep_sites[m] for q, m in enumerate(data["mirror"])}
    basis = {int(k): np.array([perm_matrix_int(int(k), p) + perm_matrix_int(int(k), p).T for p in ps])
             for k, ps in data["perms"].items()}
    raw = []
    for k, loc, self_mirrored, c in data["terms"]:
        t = [rep_sites[i] for i in loc]
        M0 = np.tensordot(np.array([int(v) for v in c], dtype=np.int64), basis[k], axes=1)
        mt = [mu[s] for s in t]
        if self_mirrored:
            raw.append((t, M0 + relabel(M0, [t.index(x) for x in mt])))
        else:
            raw.append((t, 2 * M0))
            raw.append((mt, 2 * M0))
    maps = [{rep_sites[q]: tuple(s) for q, s in enumerate(m)} for m in data["maps"]]
    sums, counts = {}, {}
    for m in maps:
        for t, M in raw:
            st, Ms = sorted_form([m[s] for s in t], M)
            key = canonical(st)
            sums[key] = sums.get(key, 0) + Ms
            counts[key] = counts.get(key, 0) + 1
    Lc = 1
    for v in counts.values():
        Lc = Lc * v // math.gcd(Lc, v)
    Den = int(data["D2"]) * Lc
    SS = np.array([[1, 0, 0, 0], [0, -1, 2, 0], [0, 2, -1, 0], [0, 0, 0, 1]], dtype=np.int64)
    bonds = bond_classes()
    corr = {}
    for key, S_ in sums.items():
        R = (SS * (Den // 4) if key in bonds else 0) - S_ * Lc
        assert (R % counts[key] == 0).all()
        corr[key] = R // counts[key]
    terms = []
    for t, M in raw:
        st, _ = sorted_form(t, M)
        sigma = [list(st).index(s) for s in t]
        inv = [0] * len(sigma)
        for i, s_ in enumerate(sigma):
            inv[s_] = i
        terms.append((t, M * Lc + relabel(corr[canonical(st)], inv)))
    return rep_sites, terms, Den


def main():
    import base64
    import zlib
    t0 = time.time()
    data = json.loads(zlib.decompress(base64.b64decode(DATA)))
    rep_sites, terms, Den = build(data)
    assert Den == int(data["Den"]), "denominator mismatch"
    E_num = int(data["E_num"])
    kmax = max(len(s) for s, _ in terms)
    cert = dict(maps=[[[list(rep_sites[q]), list(s)] for q, s in enumerate(m)] for m in data["maps"]],
                mirror=[[list(rep_sites[q]), list(rep_sites[mm])] for q, mm in enumerate(data["mirror"])])
    print("rebuilt %d rep terms, denominator %d  %.0fs" % (len(terms), Den, time.time() - t0), file=sys.stderr)
    rep_set = set(rep_sites)
    for sites, M in terms:
        assert set(sites) <= rep_set and len(set(sites)) == len(sites)
        assert (M == M.T).all(), "term not symmetric"
        assert su2_ok(len(sites), M), "term not SU(2)-invariant"
    print("(1) %d rep terms symmetric and SU(2)-invariant  %.0fs" % (len(terms), time.time() - t0), file=sys.stderr)
    # (2) all six pieces by relabeling; exact translation sum
    maps = [{tuple(a): tuple(b) for a, b in m} for m in cert["maps"]]
    for m in maps:
        assert set(m) == rep_set and len(set(m.values())) == len(m)
    def sorted_form(sites, M):
        order = sorted(range(len(sites)), key=lambda i: sites[i])
        k = len(sites)
        st = tuple(sites[i] for i in order)
        return st, M.reshape([2] * (2 * k)).transpose(order + [k + i for i in order]).reshape(2 ** k, 2 ** k)

    classes = {}
    for m in maps:
        for sites, M in terms:
            st, Ms = sorted_form([m[s] for s in sites], M)
            key = canonical(st)
            classes[key] = classes.get(key, 0) + Ms
    SS = np.array([[1, 0, 0, 0], [0, -1, 2, 0], [0, 2, -1, 0], [0, 0, 0, 1]], dtype=np.int64)
    assert Den % 4 == 0
    bonds = bond_classes()
    for key in bonds:
        assert key in classes, "bond class missing"
    for key, Msum in classes.items():
        tgt = SS * (Den // 4) if key in bonds else 0
        assert (Msum == tgt).all(), "translation class %s does not sum to its target" % (key,)
    print("(2) six pieces, %d terms, %d translation classes: each sums exactly to its target, so the translation "
          "sum is H  %.0fs" % (6 * len(terms), len(classes), time.time() - t0), file=sys.stderr)
    # (3) mirror invariance of the rep piece's term set
    mu = {tuple(a): tuple(b) for a, b in cert["mirror"]}
    assert set(mu) == rep_set and set(mu.values()) == rep_set and any(mu[s] != s for s in rep_sites)
    assert all(mu[mu[s]] == s for s in rep_sites), "the mirror map must be an involution"

    def keyed(ts):
        out = {}
        for sites, M in ts:
            order = sorted(range(len(sites)), key=lambda i: sites[i])
            k = len(sites)
            st = tuple(sites[i] for i in order)
            # reorder qubits into sorted order
            T = M.reshape([2] * (2 * k)).transpose(order + [k + i for i in order]).reshape(2 ** k, 2 ** k)
            out[st] = out.get(st, 0) + T
        return out

    K1, K2 = keyed(terms), keyed([([mu[s] for s in sites], M) for sites, M in terms])
    assert set(K1) == set(K2) and all((K1[k] == K2[k]).all() for k in K1), "rep piece not mirror-invariant"
    print("(3) rep piece invariant under the mirror  %.0fs" % (time.time() - t0), file=sys.stderr)
    # (4) PSD on the four sectors of {1, mirror, flip, mirror*flip} in S^z = 0
    n = len(rep_sites)
    idx = {s: q for q, s in enumerate(rep_sites)}
    xs = np.array([x for x in range(2 ** n) if bin(x).count("1") == n // 2], dtype=np.int64)
    N = len(xs)
    perm = [idx[mu[s]] for s in rep_sites]          # qubit q -> qubit perm[q]
    mux = np.zeros(N, dtype=np.int64)
    for q in range(n):
        mux |= ((xs >> (n - 1 - q)) & 1) << (n - 1 - perm[q])
    full = (1 << n) - 1
    imgs = [xs, mux, xs ^ full, mux ^ full]         # elements e = 0 (1), 1 (mu), 2 (F), 3 (mu F)
    imgi = [np.searchsorted(xs, v) for v in imgs]
    rep = np.minimum.reduce(imgi)
    # element taking the orbit representative to x (all elements are involutions): the e with imgi[e][x] == rep
    e_of = np.argmax(np.stack([imgi[e] == rep for e in range(4)]), axis=0)
    stab = np.stack([imgi[e] == np.arange(N) for e in range(4)]).sum(0)
    reps = np.nonzero(rep == np.arange(N))[0]
    margins, mins = [], []
    for chi in range(4):
        sign = np.array([1 - 2 * (bin(chi & e).count("1") & 1) for e in range(4)])
        ok_rep = np.array([all(sign[e] == 1 for e in range(4) if imgi[e][x] == x) for x in reps])
        rr = reps[ok_rep]
        oid = -np.ones(N, dtype=np.int64)
        oid[rr] = np.arange(len(rr))
        col = oid[rep]                               # block column of every state (-1: excluded orbit)
        sgn = sign[e_of]                             # chi of the element with y = g x_rep
        m = len(rr)
        B = np.zeros((m, m), dtype=np.float64)
        x1 = xs[rr]
        for sites, M in terms:
            k = len(sites)
            sh = [n - 1 - idx[s] for s in sites]
            mask = sum(1 << s_ for s_ in sh)
            loc = np.zeros(m, dtype=np.int64)
            for q, s_ in enumerate(sh):
                loc |= ((x1 >> s_) & 1) << (k - 1 - q)
            rest = x1 & ~mask
            for b in range(2 ** k):
                rows = np.nonzero(loc == b)[0]
                if len(rows) == 0:
                    continue
                for a in np.nonzero(M[b])[0]:
                    y = rest[rows]
                    for q, s_ in enumerate(sh):
                        y = y | (((a >> (k - 1 - q)) & 1) << s_)
                    yi = np.searchsorted(xs, y)
                    c = col[yi]
                    keep = c >= 0
                    w = 4.0 * stab[yi[keep]] * sgn[yi[keep]] * float(M[b, a])
                    np.add.at(B, (rows[keep], c[keep]), w)
        B[np.arange(m), np.arange(m)] -= float(E_num) * 4.0 * stab[rr]
        assert max(float(np.abs(B[r:r + 512]).max()) for r in range(0, m, 512)) < 2.0 ** 52
        assert all((B[r:r + 512] == B[:, r:r + 512].T).all() for r in range(0, m, 512))
        t1 = time.time()
        cholesky_inplace(B)
        g = (m + 1) * U / (1 - (m + 1) * U)
        T = upper_sumsq(B) * (1 + 2 * m * m * U) + 1e-300
        margins.append(g * T / 4.0)
        print("(4) sector %d: dimension %d, Cholesky ok, margin %.3e  (%.0fs)" % (chi, m, margins[-1], time.time() - t1), file=sys.stderr)
        del B
    margin = Fraction(max(margins) * (1 + 1e-6)).limit_denominator(10 ** 9) + Fraction(1, 10 ** 9)
    a = 6 * (Fraction(E_num) - margin) / Den / 3
    b = Fraction(-3, 8)
    print("approx [%.9f, %.9f]  total %.0fs" % (float(a), float(b), time.time() - t0), file=sys.stderr)
    print(json.dumps({"interval": [str(a), str(b)]}))


if __name__ == "__main__":
    main()
