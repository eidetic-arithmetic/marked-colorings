"""Verify the five-cube cases of Transverse-Prices.md."""
import argparse
from itertools import combinations_with_replacement, product
from pathlib import Path
import tempfile

from square_cases import formula, replay


# Entries are (flags, marks). Coordinates in a column are (Q, P, original).
SLABS = {
    ((0, 0), (0, 4), (0, 4), (2, 4), (2, 4)),
    ((0, 3), (0, 3), (2, 4), (2, 4), (2, 4)),
}

SHARED_FIVE = ((2, 5), (2, 4), (0, 5))
SHARED_FOUR = ((2, 4), (2, 4), (0, 4))
SINGLE_FIVE = ((1, 4), (2, 4), (1, 5))
SINGLE_SIX = ((1, 4), (0, 3), (1, 6))
UNFLAGGED = ((0, 2), (0, 3), (0, 5))
EXCEPTIONS = {
    tuple(sorted([SHARED_FIVE] + [SHARED_FOUR]*k + [SINGLE_FIVE]*(2-k)
                 + [SINGLE_SIX]*k + [UNFLAGGED]*(2-k)))
    for k in range(3)
}


def original_profiles(m, total):
    """Five transverse axes after removing a flag-free axis of size m - 25."""
    for flags in combinations_with_replacement(range(total+1), 5):
        if sum(flags) != total:
            continue
        sizes = []
        for i, t in enumerate(flags):
            odd_elsewhere = any(u % 2 for j, u in enumerate(flags) if i != j)
            high = m - 24 + 2*t - int(odd_elsewhere)
            if t == 0:
                high = min(high, m-25)
            sizes.append(range(max(2, 2*t), high+1))
        for counts in product(*sizes):
            profile = tuple(zip(flags, counts))
            if sum(counts) == 25 and profile == tuple(sorted(profile)):
                yield profile


def pair_options(vertical, t, s):
    # No flags in the price-twelve slab P.
    for doubles in range(t//2+1):
        b = t - 2*doubles
        for p in range(t, s-t+1):
            yield (b, s+b-p), (0, p), (t, s)
    # Two flags in P. Each old flag projects into P, all others are new.
    if t <= 2 and s >= 4 and vertical >= 4-t:
        yield (2-t, s-t), (2, 4), (t, s)


def rows(m, total):
    for profile in original_profiles(m, total):
        choices = [pair_options(m-25, t, s) for t, s in profile]
        for columns in product(*choices):
            q, p, _ = zip(*columns)
            if tuple(sorted(p)) not in SLABS:
                continue
            if sum(s for b, s in q) < 16:
                continue
            if any(a == b == 2 for (b, _), (a, _), _ in columns):
                # Every shared flag pair has two boundary groups except
                # possibly in the direction absent in P.
                if any(p_size and q_size < 2 for (_, q_size), (_, p_size), _ in columns):
                    continue
            yield tuple(sorted(columns))


def case(columns, shape):
    q, p = zip(*columns)
    f = formula(5, sum(n for _, n in q), shape, ())
    for i, (b, n) in enumerate(q):
        for key, count in [('mark', n), ('r', b)]:
            z = [v for k, v in f.names.items() if k[0] == key and k[-1] == i]
            f.at_most(z, count)
            f.at_most([-v for v in z], len(z)-count)
        if b != 2 or p[i][0] != 2:
            continue
        # Share exactly the same two positions with P.
        neighbors = [j for j in range(5) if i != j]
        dead = [j for j in neighbors if p[j][1] == 0]
        for k, v in f.names.items():
            if k[0] != 'r' or k[-1] != i:
                continue
            for j in dead or neighbors:
                x = k[1] ^ (1 << j)
                y = min(x, x ^ 31 ^ (1 << i))
                w = f.names['r', y, i]
                f.add(-v, w if dead else -w)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    seen = set()
    with tempfile.TemporaryDirectory() as folder:
        for m, total in [(30, 1), (29, 3), (30, 2)]:
            profiles = list(original_profiles(m, total))
            all_rows = set(rows(m, total))
            exceptions = all_rows & EXCEPTIONS
            if exceptions != (EXCEPTIONS if (m, total) == (30, 2) else set()):
                raise RuntimeError('Unexpected hand cases')
            tests = {tuple(sorted(((q, p) for q, p, _ in row), reverse=True))
                     for row in all_rows - exceptions}
            print('profiles', m, total, len(profiles), len(all_rows),
                  len(exceptions), len(tests-seen), flush=True)
            for columns in sorted(tests-seen):
                largest = columns[0][0][0]
                if largest not in (1, 2):
                    raise RuntimeError('Unexpected flag count')
                shapes = [(0,)] if largest == 1 else [(0, d) for d in range(1, 8)]
                for shape in shapes:
                    f = case(columns, shape)
                    checks = replay(f, Path(folder)/'case.cnf', args.solver, args.checker)
                    print(m, total, columns, shape, checks, flush=True)
            seen.update(tests)


if __name__ == '__main__':
    main()
