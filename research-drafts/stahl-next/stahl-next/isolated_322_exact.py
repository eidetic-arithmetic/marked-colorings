"""An isolated type 322 without six-set coverage. See Terminal-Accounting.md."""
import argparse
from itertools import product
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, partial_coloring, subsets
from square_cases import replay


def formula():
    f, color, palette, miss, active, inactive = partial_coloring(None)
    colors = (1, 2, 3)
    coverage = {tuple(palette(z, i) for i in colors) for z in subsets(TOP, 6)}
    old = len(f.clauses)
    f.clauses = [clause for clause in f.clauses if clause not in coverage]
    assert old - len(f.clauses) == 924

    c, v = 31, TOP ^ 31
    classes = (224, 768, 3072)
    f.add(active(c))
    for i, group in enumerate(classes, 1):
        for t in bits(group):
            f.add(palette(c | t, i))

    for z in subsets(TOP, 5):
        for x in bits(z):
            f.add(-active(z), *(miss(z ^ x ^ y) for y in bits(TOP ^ z)))
        for i in colors:
            f.add(-active(z), *(palette(z | y, i) for y in bits(TOP ^ z)))
        for y in bits(TOP ^ z):
            f.add(-active(z), *(palette(z | y, i) for i in colors))

    opts = []
    for counts in product(range(5), repeat=3):
        if sum(counts) != 5 or counts[1] > counts[2]:
            continue
        choice = f.var('opt', counts)
        opts.append(choice)
        fixed = {}
        for i, group in enumerate(classes):
            assigned = bits(c)[sum(counts[:i]):sum(counts[:i+1])]
            for t in bits(group):
                for x in bits(c):
                    fixed[c ^ x ^ t] = -1 if x in assigned else i+1
                for j, other in enumerate(classes):
                    if i != j:
                        for u in bits(other):
                            fixed[v ^ t ^ u] = 4-i-j
        for triple in product(*(bits(g) for g in classes)):
            for x in bits(c):
                fixed[v ^ sum(triple) ^ x] = -1
        fixed[c] = 0
        for z, h in fixed.items():
            f.add(-choice, active(z) if h == 0 else inactive(z) if h < 0 else color(z, h))
    f.add(*opts)
    order = sorted(subsets(TOP, 5), key=lambda z:
                   (min((z & c).bit_count(), (z & v).bit_count()), z))
    f.at_most([miss(z) for z in order], 89)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    f = formula()
    print('variables', len(f.names), 'clauses', len(f.clauses), flush=True)
    with tempfile.TemporaryDirectory() as folder:
        print(replay(f, Path(folder)/'isolated.cnf', args.solver, args.checker))


if __name__ == '__main__':
    main()
