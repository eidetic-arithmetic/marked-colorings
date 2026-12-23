"""Exact arithmetic for the sufficient frontier, with proof inputs explicit."""
from math import comb
from pathlib import Path
import json


def main():
    rows = []
    for n in range(11, 33):
        A = comb(n - 1, 3)
        D = comb(n - 5, 3) - 1
        M = A - D
        g = comb(n - 6, 2) - 1
        U = ((3 * n - 28) * A) // (4 * D)
        candidates = []
        excluded = []
        for E in range(1, max(1, U + 8 - n)):
            b = n + E - 7
            slack = b * M - comb(n, 4) - E * A
            minimum_non_hm = 4 if b <= 12 else 3
            reason = None
            if n in (11, 12):
                reason = ('Theorem thm:eleven' if n == 11 else 'Corollary cor:stahl-twelve')
            elif (n, E) == (13, 1):
                reason = 'Theorem thm:thirteen-one-mark'
            elif slack < minimum_non_hm * g:
                reason = 'Theorem thm:four' if b <= 12 else 'Theorem thm:three'
            elif (n, E) == (12, 3):
                reason = 'Theorem thm:twelve-three-marks (written stability proof)'
            row = dict(E=E, b=b, slack=slack, gap=g,
                       minimum_non_hm=minimum_non_hm)
            if reason:
                row['exclusion_input'] = reason
                excluded.append(row)
            else:
                candidates.append(row)
        Q = 1 + max((r['E'] for r in candidates), default=0)
        rows.append(dict(n=n, Q=Q, fold=4 * Q - 3,
                         required_value=n * Q - 6,
                         remaining_mark_weights=candidates, excluded=excluded,
                         status=('proved at all folds' if n in (11, 12) else
                                 'excluded as first failure' if Q == 1 else
                                 'unresolved sufficient test')))
    expected = {13: 4, 14: 4, 15: 4, 16: 5,
                **{n: 4 for n in range(17, 23)},
                **{n: 3 for n in range(23, 27)},
                **{n: 2 for n in range(27, 32)}}
    actual = {r['n']: r['Q'] for r in rows if r['Q'] > 1}
    assert actual == expected
    assert len(actual) == 19
    assert max(4 * q - 3 for q in actual.values()) == 17
    assert rows[-1]['status'] == 'excluded as first failure'
    result = dict(status='verified arithmetic conditional on named proved inputs',
                  remaining_sufficient_tests=19, largest_fold=17, rows=rows)
    out = Path(__file__).with_name('frontier.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print('Verified nineteen-test frontier: n=13..31; largest fold 17.')


if __name__ == '__main__':
    main()
