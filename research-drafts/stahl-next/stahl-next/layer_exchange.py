"""Repair of the complementary-pair argument. See One-Balanced-Color.md."""
import argparse
from pathlib import Path
import tempfile

from triple_block import X, bits, original
from square_cases import replay


def other_class(a, u):
    f = original(a, {X})
    # X = {32,64,128,256} and W replaces 32,64 by 1,2.
    f.add(f.var('color', 1 | 2 | 128 | 256 | u, 3))
    first = (1 << a)-1
    for v in bits(31 ^ first):
        f.add(f.var('color', X ^ 32 ^ v ^ 512, 0))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for a in (2, 3):
            for u in (512, 1024):
                f = other_class(a, u)
                print(a, u, len(f.names), len(f.clauses),
                      replay(f, Path(folder)/'layer.cnf', args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()
