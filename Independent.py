"""Independent.py -- Claude, 18 December 2026. Independent checks of v1.0 (Theorem 7, Corollary 8).
Python 3.10+, standard library only. Run: python3 -I Independent.py [part ...]
Parts: word relax blocks actual signed edges  (default: all).
K, L, R, S below are k1, k2, r1, r2 of Theorem 7.

Two deciders, no code shared with Threshold.py:
  sweep  -- the set-of-states sweep (left to right, one position per layer);
  middle -- a meet-in-the-middle test: all positive paths of length n from 0 are listed with their
            odd-step and even-step inventories; a doubled word exists iff a path and a second path
            with the complementary inventory (odd and even steps exchanged for I) end at the same
            state. The second path is the right half read backwards from the final zero.
First times use persistence, the stopping rule max(0, n-2r0) for F and I, and the mirror bound
max(0, p+1-r0) for M (0 when m = 1).
Rule: start r = 0; a wall a sets r = a - r.
"""
import sys
from collections import Counter
from itertools import combinations_with_replacement
from math import lcm


def sweep(L, kind):
    vals = sorted(set(L))
    one = tuple(L.count(v) for v in vals)
    if kind == "F":
        layer, steps = {(tuple(2 * c for c in one), 0)}, 2 * len(L)
    elif kind == "I":
        layer, steps = {(one, one, 0)}, 2 * len(L)
    else:
        layer, steps = {(one, 0)}, len(L)
    for pos in range(1, steps + 1):
        last = pos == steps
        nxt = set()
        for st in layer:
            if kind == "I":
                ca, cb, r = st
                row = ca if pos % 2 == 1 else cb
            else:
                row, r = st
            for j, c in enumerate(row):
                if not c:
                    continue
                r2 = vals[j] - r
                if not (((r2 > 0) if kind == "M" else (r2 == 0)) if last else r2 > 0):
                    continue
                row2 = row[:j] + (c - 1,) + row[j + 1:]
                if kind == "I":
                    nxt.add((row2, cb, r2) if pos % 2 == 1 else (ca, row2, r2))
                else:
                    nxt.add((row2, r2))
        layer = nxt
        if not layer:
            return False
    return True


def _paths(vals, cap, N):
    k = len(vals)
    layer = {((0,) * k, (0,) * k, 0)}
    for pos in range(1, N + 1):
        nxt = set()
        for a, b, r in layer:
            row = a if pos % 2 else b
            for j in range(k):
                if row[j] >= cap[j]:
                    continue
                r2 = vals[j] - r
                if r2 <= 0:
                    continue
                row2 = row[:j] + (row[j] + 1,) + row[j + 1:]
                nxt.add((row2, b, r2) if pos % 2 else (a, row2, r2))
        layer = nxt
    return layer


def middle(L, kind):
    vals = sorted(set(L))
    one = tuple(L.count(v) for v in vals)
    N = len(L)
    if kind == "M":
        return any(tuple(x + y for x, y in zip(a, b)) == one for a, b, s in _paths(vals, one, N))
    if kind == "I":
        P = _paths(vals, one, N)
        sub = lambda u, v: tuple(x - y for x, y in zip(u, v))
        return any((sub(one, b), sub(one, a), s) in P for a, b, s in P)
    two = tuple(2 * c for c in one)
    Q = {(tuple(x + y for x, y in zip(a, b)), s) for a, b, s in _paths(vals, two, N)}
    return any((tuple(x - y for x, y in zip(two, c)), s) in Q for c, s in Q)


def first_time(B, z, kind, dec=sweep):
    d = min(B)
    m, r0 = B.count(d), B.count(z)
    p = len(B) - m - r0
    top = (0 if m == 1 else max(0, p + 1 - r0)) if kind == "M" else max(0, len(B) - 2 * r0)
    if not dec(list(B) + [z] * top, kind):
        return None
    lo = 0
    while lo < top:
        mid = (lo + top) // 2
        if dec(list(B) + [z] * mid, kind):
            top = mid
        else:
            lo = mid + 1
    return lo


def states(w):
    out, r = [], 0
    for a in w:
        r = a - r
        out.append(r)
    return out


def valid(L, kind, w):
    if kind == "I":
        if Counter(w[0::2]) != Counter(L) or Counter(w[1::2]) != Counter(L):
            return False
    elif kind == "F":
        if Counter(w) != Counter(L) + Counter(L):
            return False
    elif Counter(w) != Counter(L):
        return False
    st = states(w)
    if kind == "M":
        return all(r > 0 for r in st)
    return all(r > 0 for r in st[:-1]) and st[-1] == 0


def mirror_word(L):
    """Depth-first search for a one-copy order with every state positive; smallest values first."""
    cnt = Counter(L)
    vals = sorted(cnt)
    word = []
    seen = set()

    def go(r):
        if len(word) == len(L):
            return True
        key = (tuple(cnt[v] for v in vals), r)
        if key in seen:
            return False
        for v in vals:
            if cnt[v] and v - r > 0:
                cnt[v] -= 1
                word.append(v)
                if go(v - r):
                    return True
                word.pop()
                cnt[v] += 1
        seen.add(key)
        return False

    return word if go(0) else None


def lift5(B, z, costs, H):
    """Theorem 5: D = lcm(K-1), Z = z + D H, Y(j) = z + (D + D/(K(j)-1)) H, K(j)-1 copies of Y(j)."""
    D = lcm(*(K - 1 for K in costs))
    Z = z + D * H
    Ys = [z + (D + D // (K - 1)) * H for K in costs]
    B2 = tuple(sorted(B + tuple(y for y, K in zip(Ys, costs) for _ in range(K - 1))))
    return B2, Z, Ys


def expand(w, z, costs, Z, Ys, rowwise):
    """Replace marked copies of z: the j-th marked z of a row (or of the whole word) gets block type j."""
    used = [0, 0]
    out = []
    for pos, x in enumerate(w):
        if x != z:
            out.append(x)
            continue
        side = pos % 2 if rowwise else 0
        j = used[side] % len(costs)
        used[side] += 1
        out += [Z, Ys[j]] * (costs[j] - 1) + [Z]
    return out


def check(ok, what):
    print(("PASS  " if ok else "FAIL  ") + what, flush=True)
    if not ok:
        raise SystemExit(1)


def find_word(L, kind):
    """Depth-first search returning one witness word (F, I or M), or None. Failures are memoized."""
    vals = sorted(set(L))
    one = [L.count(v) for v in vals]
    if kind == "M":
        rows, steps = [one[:]], len(L)
    elif kind == "F":
        rows, steps = [[2 * c for c in one]], 2 * len(L)
    else:
        rows, steps = [one[:], one[:]], 2 * len(L)
    word, dead = [], set()

    def go(r):
        pos = len(word)
        if pos == steps:
            return True
        row = rows[pos % 2] if kind == "I" else rows[0]
        key = (tuple(map(tuple, rows)), r, pos % 2)
        if key in dead:
            return False
        last = pos == steps - 1
        for j, v in enumerate(vals):
            if not row[j]:
                continue
            r2 = v - r
            if not ((r2 == 0) if (last and kind != "M") else r2 > 0):
                continue
            row[j] -= 1
            word.append(v)
            if go(r2):
                return True
            word.pop()
            row[j] += 1
        dead.add(key)
        return False

    return word if go(0) else None


from math import gcd


def fail_hold(B2, Z, s, q):
    return (s == 0 or not sweep(list(B2) + [Z] * (s - 1), q)) and sweep(list(B2) + [Z] * s, q)


def params(K, L):
    g = gcd(K - 1, L - 1)
    a, b = (K - 1) // g, (L - 1) // g
    return g, a, b, b - a


def phi(K, h, j):
    return abs(K - h * j)


def formula(K, L, R, S, v):
    """The proposed first time, written from the text (section 2 of the addendum)."""
    T = R + S
    if v > T:
        return None
    if v == 0:
        return 0
    if v >= R:
        return R * K + (v - R) * L
    g, a, b, h = params(K, L)
    p = (2 * K + h - 1) // (2 * h)          # nearest integer to K/h, ties down
    assert abs(K / h - p) <= 0.5 and (abs(K / h - p) < 0.5 or p < K / h)
    J = min(g * S, g * (R - v), v * p)
    q, r = divmod(J, v)
    return (v - r) * phi(K, h, q) + r * phi(K, h, q + 1)


def js_for(K, L, R, S, v):
    """The index list of section 4; j = None marks an ordinary L block (v > R)."""
    if v >= R:
        return [0] * R + [None] * (v - R)
    g, a, b, h = params(K, L)
    p = (2 * K + h - 1) // (2 * h)
    J = min(g * S, g * (R - v), v * p)
    q, r = divmod(J, v)
    return [q] * (v - r) + [q + 1] * r


def lift_D(B, z, costs, H, D):
    for K in costs:
        assert D % (K - 1) == 0
    Z = z + D * H
    Ys = {K: z + (D + D // (K - 1)) * H for K in set(costs)}
    B2 = tuple(sorted(B + tuple(Ys[K] for K in costs for _ in range(K - 1))))
    return B2, Z, Ys


def block(K, L, j, Z, C, A):
    """Section 4 of the addendum, implemented from the text."""
    g, a, b, h = params(K, L)
    if j is None:
        return [Z, A] * (L - 1) + [Z]
    u = K - h * j
    if j == 0:
        return [Z, C] * (K - 1) + [Z]
    if u >= 0:
        return [Z, C] * u + [A, C] * (b * j - 1) + [A]
    pos, neg, y, out = a * (g + j), -u, 0, []
    while pos or neg:
        if neg and y > a:
            out += [A, Z]
            neg -= 1
            y -= a
        else:
            assert pos
            out += [A, C]
            pos -= 1
            y += h
    return out + [A]


def signed(w, x):
    return sum((1 if (len(w) - 1 - i) % 2 == 0 else -1) for i, y in enumerate(w) if y == x)


def part_word():
    B2, Z, Ys = lift_D((2, 2), 3, (2, 2, 6), 8, 5)
    assert (Z, Ys[2], Ys[6]) == (43, 83, 51) and B2 == (2, 2, 51, 51, 51, 51, 51, 83, 83)
    w = [2, 43, 83, 43, 2, 51, 51, 51, 51, 51, 83]
    assert valid(list(B2) + [Z, Z], "M", w)
    assert states(w) == [2, 41, 42, 1, 1, 50, 1, 50, 1, 50, 33]
    check(True, "(2,2,6), D=5, H=8: printed one-copy word valid with the printed states; it uses "
                "both 83s, all five 51s and two 43s; its odd run 43,83,43 has signed Z count +2")
    got = []
    for L in range(2, 13):
        costs = (2, 2, L)
        D = lcm(1, L - 1)
        B2, Z, _ = lift_D((2, 2), 3, costs, 8, D)
        want = min(2, abs(L - 4)) if L > 2 else 2
        assert want == (formula(2, L, 2, 1, 1) if L > 2 else 2)
        assert all(fail_hold(B2, Z, want, q) for q in "FIM"), L
        got.append(want)
    check(True, f"(2,2,L) on B=(2,2), z=3 (old (1,1,1)), L=2..12: F, I and M each fail one step "
                f"before and hold at min(2,|L-4|) = {got} (my sweep decider)")


def part_relax():
    """Brute-force minimum of the run program: cv odd runs, each with an integer j, cost |K-hj|,
    inventory sum|j| <= cgS and sum|g+j| <= cgR. Enumerates multisets of j directly."""
    n = 0
    for K in range(2, 7):
        for L in range(K + 1, 10):
            g, a, b, h = params(K, L)
            for R in (1, 2, 3):
                for S in (1, 2, 3):
                    for v in range(1, R):
                        for c in (1, 2):
                            lo, hi = -c * g * (R + S), c * g * S
                            best = None
                            for js in combinations_with_replacement(range(lo, hi + 1), c * v):
                                if sum(abs(j) for j in js) > c * g * S:
                                    continue
                                if sum(abs(g + j) for j in js) > c * g * R:
                                    continue
                                cost = sum(phi(K, h, j) for j in js)
                                best = cost if best is None else min(best, cost)
                            assert best == c * formula(K, L, R, S, v), (K, L, R, S, v, c, best)
                            n += 1
    check(True, f"run program, brute force over all multisets of j (K=2..6, L=K+1..9, R,S=1..3, "
                f"0<v<R, c=1,2): {n} minima, each equal to c times the formula")
    k = 0
    for K in range(2, 12):
        for L in range(K + 1, 40):
            g = params(K, L)[0]
            for R in range(2, 6):
                for S in range(1, 4):
                    for v in range(1, R):
                        assert (formula(K, L, R, S, v) == v * K) == (L - K >= 2 * g * K)
                        k += 1
    check(True, f"characterization ({k} cases, K=2..11, L up to 39, R=2..5, S=1..3, 0<v<R): the "
                f"formula equals the upper end vK exactly when L - K >= 2gK")


def part_blocks():
    n = 0
    for K in range(2, 10):
        for L in range(K + 1, 17):
            g, a, b, h = params(K, L)
            W = g * a * b + a
            for lam in (1, 2, 5):
                D = lam * g * a * b
                for z in (3, 7):
                    H = z + 1
                    Z, C, A = z + D * H, z + (D + D // (K - 1)) * H, z + (D + D // (L - 1)) * H
                    assert (C - Z, A - Z) == (b * lam * H, a * lam * H) and A == z + W * lam * H
                    for j in [None] + list(range(0, g * 4 + 1)):
                        w = block(K, L, j, Z, C, A)
                        jj = -g if j is None else j
                        assert len(w) % 2 == 1
                        assert (signed(w, C), signed(w, A), signed(w, Z)) == (-a * (g + jj), b * jj,
                                                                              K - h * jj)
                        assert (w.count(C), w.count(A), w.count(Z)) == (a * abs(g + jj), b * abs(jj),
                                                                        abs(K - h * jj))
                        for x in (0, 1, z - 1, z):
                            r = x
                            for i, e in enumerate(w):
                                r = e - r
                                assert r > 0 or (i == len(w) - 1 and x == z and r == 0)
                            assert r == z - x
                        n += 1
    check(True, f"blocks of section 4 built from the text: K=2..9, L=K+1..16, lambda=1,2,5 "
                f"(nonminimal D), z=3,7, j=0..4g and the L block: {n} blocks, each odd, with signed "
                f"counts (-a(g+j), bj, K-hj) and actual counts (a|g+j|, b|j|, |K-hj|), every "
                f"internal state positive from inputs 0, 1, z-1, z, output z - x")


def expand_word(w, z, B, costs, K, L, R, S, v, kind, lam=1):
    g, a, b, h = params(K, L)
    H = z + 2 * max(B) + 1
    D = lam * g * a * b
    B2, Z, Ys = lift_D(B, z, costs, H, D)
    C, A = Ys[K], Ys[L]
    blocks = [block(K, L, j, Z, C, A) for j in js_for(K, L, R, S, v)]
    need = {"M": [v], "F": [2 * v], "I": [v, v]}[kind]
    out = []
    for pos, x in enumerate(w):
        side = pos % 2 if kind == "I" else 0
        if x == z and need[side]:
            idx = (v - need[side]) % v if kind != "F" else (2 * v - need[side]) % v
            need[side] -= 1
            out += blocks[idx]
        else:
            out.append(x)
    assert not any(need)
    have = Counter(out)
    full = Counter(B2) if kind == "M" else Counter(B2) + Counter(B2)
    surplus = full - Counter(e for e in out if e != Z)
    surplus = {e: c for e, c in surplus.items() if c}
    assert set(surplus) <= {C, A}
    if kind == "M":
        out += sorted(e for e, c in surplus.items() for _ in range(c))
    else:
        d = min(B)
        k = next(i for i in range(1, len(out) - 1) if out[i] == d)
        assert all(c % 2 == 0 for c in surplus.values())
        out = out[:k] + [e for e, c in surplus.items() for _ in range(c)] + out[k:]
    t = have[Z] // (1 if kind == "M" else 2)
    return B2, Z, out, t


def part_actual():
    # (a) constructive upper bound on actual bases, all three orders, both rows for I
    bases = [((2, 2), 3), ((2, 2, 7), 5), ((2, 2, 9, 9), 7), ((3, 3, 3, 7), 5), ((2, 2, 7, 9, 9), 7),
             ((2, 2, 14, 16, 18, 35, 47), 28), ((2, 2, 9, 9, 14, 14, 19, 24), 7),
             ((3, 3, 17, 27, 34, 41), 20), ((2, 2, 9, 13, 18, 25), 11)]
    tuples = [(2, 3, 1, 1), (2, 4, 2, 1), (2, 6, 2, 1), (2, 7, 3, 2), (3, 5, 2, 1), (3, 7, 2, 2),
              (3, 4, 3, 1), (4, 7, 2, 1), (2, 5, 4, 1), (3, 9, 3, 2)]
    n = 0
    for B, z in bases:
        tr = [first_time(B, z, q) for q in "FIM"]
        for q, v in zip("FIM", tr):
            if not v:
                continue
            L0 = list(B) + [z] * v
            w = find_word(L0, q)
            for K, L, R, S in tuples:
                if v > R + S:
                    continue
                costs = (K,) * R + (L,) * S
                for lam in (1, 3):
                    B2, Z, w2, t = expand_word(w, z, B, costs, K, L, R, S, v, q, lam)
                    assert t == formula(K, L, R, S, v), (B, z, q, K, L, R, S, v, t)
                    assert valid(list(B2) + [Z] * t, q, w2), (B, z, q, K, L, R, S, v)
                    n += 1
        print(f"   {B}, z={z}, old {tuple(tr)}: words at the formula built and valid", flush=True)
    check(True, f"construction on actual bases (sharp v=1,2,3; m=3; an original z; unequal triples "
                f"(1,2,2), (1,1,2), (3,3,4), (2,inf,inf)) with 10 cost pairs and lambda=1,3: {n} words "
                f"from witnesses of my own search, each valid with exactly the formula's count of Z")
    # (b) exact lower bound on actual lists: fail one step before the formula
    m = 0
    pairs = [(2, 3, 2, 1), (2, 4, 2, 1), (2, 5, 2, 1), (2, 6, 3, 1), (3, 5, 2, 1), (3, 7, 2, 1),
             (3, 4, 3, 1), (2, 5, 3, 2), (4, 7, 3, 1), (2, 3, 3, 1), (2, 7, 2, 1), (3, 6, 2, 1),
             (4, 5, 3, 1), (2, 9, 3, 1), (5, 9, 2, 1), (2, 3, 4, 2), (2, 4, 4, 1), (3, 5, 3, 1)]
    for B, z in [((2, 2), 3), ((2, 2, 7), 5), ((2, 2, 9, 9), 7), ((3, 3, 3, 7), 5),
                 ((2, 2, 7, 9, 9), 7), ((2, 2, 9), 5)]:
        tr = [first_time(B, z, q) for q in "FIM"]
        for K, L, R, S in pairs:
            costs = (K,) * R + (L,) * S
            if len(B) + sum(c - 1 for c in costs) > 15:
                continue
            B2, Z, _ = lift_D(B, z, costs, z + 2 * max(B) + 1, lcm(K - 1, L - 1))
            for q, v in zip("FIM", tr):
                assert fail_hold(B2, Z, formula(K, L, R, S, v), q), (B, z, costs, q)
                m += 1
    check(True, f"actual decisions: {m} new first times on sharp bases v=1,2,3, (2,2,9) z=5, m=3 and "
                f"an original z, with 18 cost pairs (new base size <= 15): each fails one step before "
                f"the formula and holds at it")


def signed_min(K, h, v, N, lo=-3, extra=3):
    """Minimum of sum |K - h j| over lists of v integers j with sum <= N, entries in the window
    [lo, N - (v-1)*lo + extra] (negative entries allowed). The window is a computational choice,
    not a proof; part_signed checks on a subgrid that a much wider window gives the same values."""
    top = N - (v - 1) * lo + extra
    dp = {0: 0}
    for i in range(v):
        cap = N - (v - 1 - i) * lo      # the remaining entries are each >= lo
        nd = {}
        for s, c in dp.items():
            for j in range(lo, top + 1):
                t = s + j
                if t > cap:
                    break
                cc = c + abs(K - h * j)
                if nd.get(t, cc + 1) > cc:
                    nd[t] = cc
        dp = nd
    return min(c for s, c in dp.items() if s <= N)


def part_signed():
    """Page 9 claim and Corollary 8 (both directions) against an exact signed-list minimum,
    on a grid wider than Threshold.py's; negative indices are allowed."""
    n = zero = full = 0
    for K in range(2, 13):
        for L in range(K + 1, 61):
            g, a, b, h = params(K, L)
            for R in range(2, 7):
                for S in range(1, 5):
                    for v in range(1, R):
                        N = g * min(S, R - v)
                        if v * N > 400:
                            continue
                        m = signed_min(K, h, v, N)
                        assert m == formula(K, L, R, S, v), (K, L, R, S, v, m)
                        assert (m == v * K) == (h >= 2 * K), (K, L, R, S, v)
                        assert (m == 0) == (K % h == 0 and v * (K // h) <= N), (K, L, R, S, v)
                        zero += m == 0
                        full += m == v * K
                        n += 1
    # wider entry windows on a subgrid: the minimum does not move
    w = 0
    for K in range(2, 8):
        for L in range(K + 1, 20):
            g, a, b, h = params(K, L)
            for R, S, v in ((2, 1, 1), (3, 2, 1), (3, 2, 2), (4, 3, 2), (5, 2, 3)):
                N = g * min(S, R - v)
                assert signed_min(K, h, v, N) == signed_min(K, h, v, N, lo=-8, extra=12)
                w += 1
    check(True, f"signed-list minimum (entries of any sign, sum <= N): K=2..12, L=K+1..60, R=2..6, "
                f"S=1..4, 0<v<R: {n} cases; each minimum equals the Theorem 7 formula; it equals vk1 "
                f"exactly when h >= 2k1 ({full} cases) and 0 exactly when h | k1 and v k1/h <= N "
                f"({zero} cases); {w} minima unchanged with a wider entry window")
    # targeted cases named in the request
    tie = [(K, L) for K in range(2, 13) for L in range(K + 1, 400) if params(K, L)[3] == 2 * K]
    for K, L in tie:
        g, a, b, h = params(K, L)
        for R, S, v in ((2, 1, 1), (3, 1, 2), (4, 2, 1), (5, 3, 2)):
            N = g * min(S, R - v)
            assert formula(K, L, R, S, v) == v * K == signed_min(K, h, v, N)
            assert phi(K, h, 1) == phi(K, h, 0) == K
    small = []
    for K in range(2, 13):
        for L in range(K + 1, 80):
            g, a, b, h = params(K, L)
            if K % h:
                continue
            e = K // h
            for R in range(2, 7):
                for S in range(1, 5):
                    for v in range(1, R):
                        N = g * min(S, R - v)
                        if v * e > N:
                            m = signed_min(K, h, v, N)
                            assert m == formula(K, L, R, S, v) > 0
                            small.append((K, L, R, S, v, N, m))
    check(True, f"tie h = 2k1: {len(tie)} cost pairs with k1 <= 12, each at four (r1,r2,v): the wait is "
                f"vk1 and phi(1) = phi(0) = k1, so the tie rule does not matter; h | k1 with too small "
                f"a budget: {len(small)} cases, every one positive (e.g. {small[0]} as "
                f"(k1,k2,r1,r2,v,N,wait))")


def part_edges():
    """Corollary 8 on actual lifted bases: the wait fails one step before the formula and holds at it."""
    cases = [  # (K, L, R, S): comment
        (2, 4, 2, 1),   # h = 2 | k1 = 2, eta = 1, N = 1 >= v: zero
        (3, 5, 2, 1),   # g = 2, h = 1 | 3, eta = 3 > N = 2: budget too small, wait phi(2) = 1
        (4, 6, 2, 1),   # h = 2 | 4, eta = 2 > N = 1: budget too small, wait phi(1) = 2
        (2, 6, 2, 1),   # tie h = 4 = 2k1: upper end 2
        (2, 5, 2, 1),   # h = 3 = 2k1 - 1: one below the tie, wait 1
        (2, 6, 3, 1),   # tie at v = 2 for the sharp v=2 base: upper end 4
        (2, 3, 3, 1),   # h = 1: eta = 2, N = 1 (v = 2) or 2 (v = 1)
        (3, 7, 2, 1),   # g = 2, h = 2, eta = 1 (3/2 rounds down), N = 2
    ]
    n, seen = 0, []
    for B, z in [((2, 2), 3), ((2, 2, 7), 5), ((3, 3, 3, 7), 5)]:
        tr = [first_time(B, z, q) for q in "FIM"]
        for K, L, R, S in cases:
            costs = (K,) * R + (L,) * S
            if len(B) + sum(c - 1 for c in costs) > 15:
                continue
            B2, Z, _ = lift_D(B, z, costs, z + 2 * max(B) + 1, lcm(K - 1, L - 1))
            for q, v in zip("FIM", tr):
                if not v or v >= R:
                    continue
                want = formula(K, L, R, S, v)
                assert fail_hold(B2, Z, want, q), (B, z, costs, q, v, want)
                seen.append(((K, L, R, S), v, want))
                n += 1
    kinds = sorted(set((c, v, w) for c, v, w in seen))
    check(True, f"Corollary 8 edge cases on actual lifted bases (old v=1 and v=2, m=2 and m=3): {n} "
                f"decisions, each failing one step before the formula and holding at it; "
                f"(costs k1,k2,r1,r2; v; wait): " + "; ".join(f"{c} v={v}: {w}" for c, v, w in kinds))
    got = []
    for L in range(3, 15):
        costs = (2, 2, L)
        B2, Z, _ = lift_D((2, 2), 3, costs, 8, lcm(1, L - 1))
        want = min(2, abs(L - 4))
        assert formula(2, L, 2, 1, 1) == want
        if len(B2) <= 15:
            assert all(fail_hold(B2, Z, want, q) for q in "FIM"), L
        got.append(want)
    check(True, f"(2,2,L), v = 1: N = 1 and the one-index minimum min(phi(0), phi(1)) = min(2,|L-4|) "
                f"= {got} for L = 3..14 (formula); actual fail/hold on B=(2,2), z=3 where the new base "
                f"has at most 15 entries")


PARTS = {"word": part_word, "relax": part_relax, "blocks": part_blocks, "actual": part_actual,
         "signed": part_signed, "edges": part_edges}


def main():
    if not __debug__:
        raise SystemExit("run without -O")
    names = sys.argv[1:] or list(PARTS)
    for n in names:
        print(f"== {n}", flush=True)
        PARTS[n]()
    print("PASS (" + ", ".join(names) + ")")


if __name__ == "__main__":
    main()
