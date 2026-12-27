"""An extra point in the third class at the opposite layer."""
import argparse
from pathlib import Path
import tempfile

from layer_terminal import K, P, V, X, bits, original, subsets, replay


def extra(a):
    f = original(4, {X})
    f.add(f.var('color', 387 | 512, 3))
    opts = []
    for omitted in (0, 64, 256):
        for label in ((1, 2) if omitted else (0,)):
            opt = f.var('option', omitted, label)
            opts.append(opt)

            def yes(*args):
                f.add(-opt, f.var(*args))

            group = X ^ 32 ^ omitted
            for z in bits(X):
                status = 2 if z == 32 else label if z == omitted else 0
                d = P ^ a ^ z
                for r in bits(K):
                    s, t = X ^ z ^ a ^ r, X ^ z ^ V ^ r
                    if status == 1:
                        yes('active', s)
                    else:
                        yes('color', s, 1)
                    if status == 2:
                        yes('active', t)
                    else:
                        yes('color', t, 2)
                    if status:
                        yes('color', d ^ r, status)
                        continue
                    yes('active', d ^ r)
                    for y in bits(group ^ z | (K ^ r)):
                        yes('palette', d ^ r ^ y, 3)
                    yes('palette', d ^ r ^ a, 1)
                    yes('palette', d ^ r ^ V, 2)
                if not status:
                    for b in bits(d):
                        for q in subsets(K, 2):
                            yes('color', d ^ b ^ q, 3)
    f.add(*opts)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for a in (1, 4):
            f = extra(a)
            print(a, replay(f, Path(folder)/'extra.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()
