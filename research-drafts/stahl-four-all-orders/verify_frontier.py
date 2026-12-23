"""Exact arithmetic for the sufficient frontier, with proof inputs explicit."""
from math import comb
from pathlib import Path
import json
from verify_pair_prices import certificates
from verify_marked_pairs import check
from verify_core import verify



def main():
    checked = verify()
    prior = {}
    rows = []
    prices = certificates()
    check()
    used = set()
    for n in range(11, 33):
        A = comb(n - 1, 3)
        D = comb(n - 5, 3) - 1
        M = A - D
        g = comb(n - 6, 2) - 1
        U = ((3 * n - 28) * A) // (4 * D)
        excluded = []
        for E in range(1, max(1, U + 8 - n)):
            b = n + E - 7
            slack = b * M - comb(n, 4) - E * A
            minimum_non_hm = 5 if b <= 14 else 3
            reason = None
            if n in (11, 12):
                reason = ('Theorem thm:eleven' if n == 11 else 'Corollary cor:stahl-twelve')
            elif (n, E) == (13, 1):
                reason = 'Theorem thm:thirteen-one-mark'
            elif slack < (4 if b <= 12 else 3) * g:
                reason = 'Theorem thm:four' if b <= 12 else 'Theorem thm:three'
            row = dict(E=E, b=b, slack=slack, gap=g,
                       minimum_non_hm=minimum_non_hm)
            if reason:
                row['exclusion_input'] = reason
                excluded.append(row)
            else:
                row["support_exclusions"] = {}
                for z in range(1, E+1):
                    if (n,E,z) == (13,3,1):
                        row["support_exclusions"][z] = "Proposition prop:thirteen-concentrated"
                        continue
                    if (n,E,z) == (16,1,1):
                        row["support_exclusions"][z] = "Proposition prop:sixteen-one"
                        continue
                    if n in (17,18) and E == z <= 2:
                        row["support_exclusions"][z] = "Theorem thm:seventeen"
                        continue
                    if (n,E,z) in prices:
                        used.add((n,E,z))
                        row["support_exclusions"][z] = "Corollary cor:pair-prices"
                    else:
                        assert (n,E,z) in checked
                        prior[n] = max(prior.get(n,1), E-z+2)
                        row["support_exclusions"][z] = "Theorem thm:core"
                row['exclusion_input'] = 'See support_exclusions'
                excluded.append(row)
        rows.append(dict(n=n, intermediate_Q=prior.get(n),
                         remaining_mark_weights=[], excluded=excluded,
                         status='proved at all folds'))
    assert used == set(prices)
    assert prior == {13:3, 14:3, 15:3, 16:3}
    result = dict(status='verified arithmetic conditional on named proved inputs',
                  remaining_sufficient_tests=0, largest_fold=None, rows=rows)
    out = Path(__file__).with_name('frontier.json')
    out.write_text(json.dumps(result, indent=2) + '\n')
    print('Verified empty frontier for set size four.')


if __name__ == '__main__':
    main()
