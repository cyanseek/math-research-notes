"""Audit the visited vertices of the Lean split using literal triples and sets.
Run this script with the path to WeightedSchurMasks.lean. No Lean parser or
proof checker is implemented here. The Lean kernel checks all implications.
"""
from pathlib import Path
import re
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def graph(d):
    unit = [set() for _ in range(d)]
    pair = [[set() for _ in range(d)] for _ in range(d)]
    triples = 0
    for x in range(1, d):
        for y in range(x, d):
            z = x + y
            if z + x > d:
                continue
            triples += 1
            if x == y:
                unit[x].add(z)
                unit[z].add(x)
            else:
                for a, b, c in [(x, y, z), (y, z, x), (z, x, y)]:
                    pair[a][b].add(c)
                    pair[b][a].add(c)
    return unit, pair, triples


def read_headers(source):
    matches = re.findall(
        r'theorem (closed|branch[0-9]+)\s*:\s*Cert ([0-9 ]+) :=', source
    )
    hd = {}
    for key, sentence in matches:
        i = 0 if key == 'closed' else int(key[6:])
        require(i not in hd, 'repeated name')
        row = tuple(map(int, sentence.split()))
        require(len(row) == 10, 'wrong arity')
        hd[i] = row
    require(0 in hd and len(hd) == 565, 'wrong split')
    return hd


def mask(values):
    return sum(1 << x for x in values)


def check_header(todo, classes, bans, row):
    require(row[:2] == (len(todo), mask(todo)), 'assignment domain')
    for j, members in enumerate(classes):
        expected = mask(members) + mask(128 - x for x in members)
        require(expected == row[2 + 2*j], 'member mask')
        require(mask(bans[j]) == row[3 + 2*j] & ((1 << 62) - 2), 'exclusions')


def run(source):
    unit, pair, triples = graph(62)
    hd = read_headers(source)
    todo = set(range(1, 62))
    classes = [set() for _ in range(4)]
    bans = [set() for _ in range(4)]
    root = hd[0]
    for k in (0, 1, 2, 3):
        altered = list(root)
        altered[k] ^= 2
        try:
            check_header(todo, classes, bans, altered)
        except ValueError:
            continue
        raise ValueError('mutation survived')
    calls = hits = dead = 0

    def visit(used):
        nonlocal calls, hits, dead
        i = calls
        calls += 1
        require(todo, 'a valid coloring survived')
        if i in hd:
            check_header(todo, classes, bans, hd[i])
            hits += 1
        a, b, c, d = bans
        if todo & a & b & c & d:
            dead += 1
            return
        tr = todo & ((a & b & (c | d)) | (c & d & (a | b)))
        two = todo & ((a & b) | (c & d) | ((a | b) & (c | d)))
        x = min(tr or two or todo)
        todo.remove(x)
        for j in range(min(4, used + 1)):
            if x in bans[j]:
                continue
            before = bans[j]
            bans[j] = before.union(unit[x], *(pair[x][y] for y in classes[j]))
            classes[j].add(x)
            visit(max(j+1, used))
            classes[j].remove(x)
            bans[j] = before
        todo.add(x)

    visit(0)
    require(calls == 518548 and hits == len(hd), 'incomplete audit')
    print(f'triples={triples} calls={calls} exhausted={dead} '
          f'headers={hits} controls=4')


if __name__ == '__main__':
    run(Path(sys.argv[1]).read_text(encoding='utf8'))
