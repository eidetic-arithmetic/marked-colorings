"""Verify the weighted bound in Flag-Price.md with the square RUP checker."""
import argparse
from pathlib import Path
import tempfile

from square_cases import formula, patterns, replay


def problems():
    # m<16 is excluded separately. For m>=24, m-F>=m/2 suffices.
    for m in range(16, 24):
        need = m-11
        for shape in patterns(5, m):
            if len(shape) >= 7 or 5*len(shape) < need:
                continue
            # No choice of a witness required at the origin.
            f = formula(5, m, shape, ())
            other = [v for key, v in f.names.items() if key[0] == 'r' and key[-1] != 0]
            if len(other) != 32:
                raise RuntimeError("Expected eight opposite pairs on each other axis")
            f.at_most([-x for x in other], len(other) - (need-len(shape)))
            yield m, shape, f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for m, shape, f in problems():
            print(m, shape, len(f.names), len(f.clauses),
                  replay(f, Path(tmp)/'flags.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()
