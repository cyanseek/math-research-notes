"""Independent small-instance checks for Many.md (Python 3.10+)."""
from itertools import permutations, combinations, product
from collections import Counter
from functools import lru_cache


def require(ok, info):
    if not ok:
        raise ValueError(info)


def sign(v):
    return int(v[0] > v[1])


def p(v, w):
    if v[0] == w[0]:
        return sign(v) * (sign(v) ^ sign(w))
    if v[1] == w[1]:
        return (1 - sign(v)) * (sign(v) ^ sign(w))
    return 0


def B(v, w, z):
    return (((sign(v) ^ sign(w)) & (sign(w) ^ sign(z)))
            ^ p(v, w) ^ p(v, z) ^ p(w, z))


def local_checks():
    pairs = list(permutations(range(4), 2))
    for v, w, z in product(pairs, repeat=3):
        t = B(v, w, z)
        require(t == B(v[::-1], w[::-1], z[::-1]), "reversal")
        require(not t or all(v[i] != w[i] or w[i] != z[i] for i in range(2)),
                "constant coordinate")
    for v, w, z, u in product(pairs, repeat=4):
        require(B(w, z, u) ^ B(v, z, u) ^ B(v, w, u) ^ B(v, w, z) == 0,
                "not closed")
    print("local triples", len(pairs)**3, "quadruples", len(pairs)**4)


def test_family(n, ranks, label):
    nflags = count = witnesses = initial = 0
    patterns = Counter()
    for l in ranks:
        sets = [frozenset(A) for size in (l, l+1)
                for A in combinations(range(n), size)]
        require(all(label(l, A) != label(l, C) for A, C in combinations(sets, 2)
                    if not A & C), "not disjoint-compatible")

    @lru_cache(None)
    def face(blocks):
        z = next(i for i, block in enumerate(blocks) if 0 in block)
        other = min((min(block), i) for i, block in enumerate(blocks) if z != i)
        side = int(other[1] > z)

        def read(seq, l, bit):
            subset = frozenset()
            for block in seq:
                subset |= block
                if len(subset) >= l:
                    return label(l, subset) if len(subset) <= l+1 else -1-bit
            raise ValueError("empty list")
        labels = [(read(blocks, l, side), read(reversed(blocks), l, 1-side))
                  for l in ranks]
        require(all(a != b for a, b in labels), "collision")
        return side, labels

    for pi in permutations(range(n)):
        if pi[0] > pi[-1]:
            continue
        ok = all(label(l, frozenset(word[:l])) != label(l, frozenset(word[:l+1]))
                 for word in (pi, pi[::-1]) for l in ranks)
        witnesses += ok
        for order in permutations(range(1, n)):
            nflags += 1
            cuts = [0, n]
            flag = []
            for j in order:
                cuts = sorted(cuts + [j])
                flag.append(face(tuple(frozenset(pi[a:b])
                                       for a, b in zip(cuts, cuts[1:]))))
            start = n-2-2*len(ranks)
            changes = [a[0] != b[0] for a, b in zip(flag, flag[1:])]
            initial += all(changes)
            if not all(changes[:start]):
                continue
            for ix, l in enumerate(ranks):
                off = start + 2*ix
                if not B(*(v[1][ix] for v in flag[off:off+3])):
                    break
            else:
                require(ok, "detector without changes")
                for ix, l in enumerate(ranks):
                    off = start + 1 + 2*ix
                    require(set(order[off:off+2]) == {l, n-l}, "cut order")
                patterns[pi] += 1
                count += 1
    require(initial == 1 and count % 2 == 1 and witnesses > 0, "parity count")
    print("n", n, "ranks", ranks, "flag pairs", nflags, "initial", initial,
          "modified", count, "corresponding orders", len(patterns),
          "direct witnesses", witnesses)
    face.cache_clear()


def histograms():
    # Pure count checks. Avoidance is unnecessary for the one-step identity.
    n = 5
    e = {frozenset(): 0}
    maxima = {frozenset(): (0, 0, 0)}
    step = jumps = 0
    for size in range(1, n+1):
        for sub in combinations(range(n), size):
            S = frozenset(sub)
            def color(A):
                return (sum(2**i for i in A)**2 + 3*len(A) + max(A)) % 3
            allcounts = [Counter(color(order[:i]) for i in range(1, size+1))
                         for order in permutations(sub)]
            M = tuple(max(t[j] for t in allcounts) for j in range(3))
            maxima[S] = M
            e[S] = sum(M) - size
            P = tuple(M[j] - (color(S) == j) for j in range(3))
            for a in S:
                A = S - {a}
                require(all(x <= y for x, y in zip(maxima[A], P)), "extension")
                require(sum(P) - sum(maxima[A]) == e[S] - e[A], "cost")
                require((e[A] == e[S]) == (maxima[A] == P), "jump")
                jumps += e[S] > e[A]
                step += 1
    require(0 < jumps < step, "both cases needed")
    print("histogram edges", step, "strict", jumps)


def controls():
    # At n = 3, l = 1 the two end sets of size 2 would overlap.
    # Pick the winner of each pair cyclically, so nobody wins twice.
    def cyclic(A):
        return next(x for x in A if (x-1) % 3 not in A)
    universe = [{x} for x in range(3)] + [set(A) for A in combinations(range(3), 2)]
    require(all(cyclic(A) != cyclic(B) for A, B in combinations(universe, 2)
                if not A & B), "invalid control")
    require(not any(cyclic({a, b}) != a and cyclic({b, c}) != c
                    for a, b, c in permutations(range(3))), "size control")
    # A constant label drops the disjointness condition.
    constant = lambda A: 0
    require(not any(constant(w[:1]) != constant(w[:2]) and
                    constant(w[-1:]) != constant(w[-2:]) for w in permutations(range(4))),
            "constant-label control")
    print("undersized cyclic control and constant labels: no simultaneous witness")


if __name__ == "__main__":
    local_checks()
    histograms()
    test_family(4, (1,), lambda l, A: min(A))
    test_family(6, (2, 1), lambda l, A: min(A))
    test_family(6, (2, 1), lambda l, A: min(min((5-i) % 6 for i in A), 7-2*l))
    controls()
