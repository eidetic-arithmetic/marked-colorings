"""The four-class factor in Four-Shapes.md."""
from collections import Counter
from math import comb

from terminal_accounting import options, sub


def total(n, k, f, d, g):
    r = 9-n-k
    count = {(4, 1, 0): (k+2)*g,
             (3, 2, 0): (comb(k+2, 2)-k-1)*d,
             (3, 1, 1): r*(k+2)*d}
    profile = (n-4, k, r)
    count[profile] = max(count.get(profile, 0), (k+1)*f)
    return sum(count.values())


def main():
    for n in range(4, 10):
        for k in range(min(2, 9-n)+1):
            rows = [(f, d, g) for f, d, g in options(4, n-4)
                    if total(n, k, f, d, g) <= 89]
            if rows:
                print(n, k, rows)
    rows = [(15,)]
    for n in range(5, 8):
        fresh = 1 << (n-1)
        rows = [(*H, fresh | t) for H in rows for t in
                {d for h in H for d in sub(h, 3)}]
        counts = Counter()
        for H in rows:
            D = {d for h in H for d in sub(h, 3)}
            g = sum(t not in H and any(d & t == d for d in D)
                    for t in sub((1 << n)-1, 4))
            counts[total(n, 0, len(H), len(D), g)] += 1
        print(n, len(rows), sorted(counts.items()))


if __name__ == '__main__':
    main()
