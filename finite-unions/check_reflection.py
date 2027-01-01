"""Independent set-based audit of the reflected Schur obstruction.

Run without arguments. Optionally pass FiniteUnionsMasks.lean to check
all 49 theorem statements against the search. Requires Python 3.10+.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise AssertionError(message)


def valid(word):
    """Check reflection and all positive integer sums in range."""
    n = len(word)
    return (word == word[::-1] and
            all(not (word[x-1] == word[y-1] == word[x+y-1])
                for x in range(1, n) for y in range(1, n-x+1)))


def solve(n, colors, *, audit=False):
    """Returns a witness, if any, and a count of visited search states."""
    mod = n + 1
    universe = frozenset(range(1, mod // 2 + 1))
    records = {}
    calls = 0
    leaves = 0

    @lru_cache(maxsize=8192)
    def forbidden(occupied):
        # Recompute from sets. For a reflected class, differences are
        # sums modulo n+1 and modular wraparound gives the same test.
        sums = {(x+y) % mod for x in occupied for y in occupied}
        return frozenset(x for x in universe
                         if x in sums or (2*x) % mod in occupied
                         or (3*x) % mod == 0)

    def dfs(todo, classes):
        nonlocal calls, leaves
        start = calls
        calls += 1
        if not todo:
            word = tuple(next(i for i, s in enumerate(classes) if x in s)
                         for x in range(1, mod))
            require(valid(word), "bad witness")
            return word
        bans = [forbidden(s) for s in classes]
        x = max(todo, key=lambda v: (sum(v in b for b in bans), v))
        children = 0
        for i, s in enumerate(classes):
            if x not in bans[i]:
                children += 1
                updated = s | {x, mod-x}
                child = classes[:i] + (updated,) + classes[i+1:]
                result = dfs(todo - {x}, child)
                if result is not None:
                    return result
            if not s:
                break
        if children == 0:
            leaves += 1
        if audit:
            records[start] = (calls - start, todo, classes, bans)
        return None

    result = dfs(universe, (frozenset(),) * colors)
    return result, calls, leaves, records


def bits(s):
    return sum(1 << x for x in s)


def check_headers(path, records):
    text = path.read_text(encoding="utf-8")
    matches = re.findall(
        r"theorem (closed|branch[0-9]+)\s*:\s*Cert ([0-9 ]+) :=", text
    )
    require(len(matches) == 49, "expected 49 Lean declarations")
    mask = (1 << 33) - 2
    actual_ids = set()
    for name, values in matches:
        index = 0 if name == "closed" else int(name[6:])
        require(index not in actual_ids, "duplicate header")
        actual_ids.add(index)
        size, todo, classes, bans = records[index]
        given = list(map(int, values.split()))
        expected = [len(todo), bits(todo)]
        for members, exclusions in zip(classes, bans):
            expected.extend([bits(members), bits(exclusions)])
        for k in (3, 5, 7, 9):
            given[k] &= mask
        require(given == expected, f"mismatch at {name}, subtree size {size}")
    required_ids = {0}
    for start, (size, *_rest) in records.items():
        if size <= 5000:
            continue
        child = start + 1
        while child < start + size:
            required_ids.add(child)
            child += records[child][0]
    require(actual_ids == required_ids, "subtree partition differs")
    terminal = sum(records[i][0] <= 5000 for i in actual_ids)
    require(terminal == 29, "expected 29 terminal computations")
    print("49 headers match, including 29 terminal computations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", nargs="?", type=Path)
    args = parser.parse_args()
    for n, k in ((4, 2), (13, 3)):
        w, *_ = solve(n, k)
        require(w is not None and valid(w), "lost positive instance")
        print(f"witness on {n}:", "".join(str(i+1) for i in w))
    result, count, leaves, records = solve(64, 4, audit=True)
    require(result is None and count == 72117, "unexpected tree")
    print(f"64 points, 4 colors: impossible, {count} states, {leaves} dead ends")
    if args.lean:
        check_headers(args.lean, records)


if __name__ == "__main__":
    main()
