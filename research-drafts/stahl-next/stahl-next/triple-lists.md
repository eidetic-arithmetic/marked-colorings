# A prescribed triple beside five lists

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On twelve points take any triple and $t\le5$ distinct four-sets.
Give a perfect matching cost four for each of these four-sets
having no internal edge, and one for each of $22-3t$ prescribed
five-sets having no internal edge. Repetitions among the five-sets
are allowed. **Some perfect matching has an edge in the triple
and total cost at most nine.**

In particular prescribe the triple, two arbitrary five-sets and
five lists of the following form.

* A list has at most four entries, or
* after dropping at most one entry, the remaining entries
  are distinct extensions of a common four-set.

There is a matching hitting the triple and retaining at most
nine entries in all, including the two arbitrary sites. The extra
site in a list can be arbitrary. Thus the result applies to
[admissible lists](six-centers.md#a-matching-lemma) and works
with [arbitrary weights](ten-losses.md#theorem) in the coloring
problem.

For distinct four-sets take one from each long list, giving
$4(5-t)+t+2=22-3t$ individual sites. A retained four-set has
just four retained extensions. For repeated four-sets use the
proof below, which always hits all the distinct four-sets for
$t\le3$. A repeated list then needs only its extra site. If
$t=4$ and there is a repetition, hit all four and allow all
seven extra sites. A matching hitting all four always exists.

## Frequency test

Run `leancap-run bash replay-triple-lists.sh`. The
[checker](triple_lists.cpp) uses the [same canonical enumeration](six-centers.md#counting-perfect-matchings)
as for six lists. For each list of distinct four-sets append
the triple, requiring just that it use the lowest available
points of each cell of equal membership. The functions in
[matching_sites.hpp](matching_sites.hpp) enumerate all 10395
perfect matchings by choosing each successive mate of the least
unpaired point.

Keep only matchings hitting the triple. Among them let $k$ hit
every four-set and $j$ miss exactly one. First use the pool
of $k$. With maximum retention frequency $m$ over the 792
five-sets, test
$$
                  (22-3t)m<10k.
$$
For $t=5$ it suffices that $k>0$. Otherwise include the $j$
matchings too and recompute $m$. This time
$$
                  (22-3t)m<10k+6j
$$
always holds. Thus even allowing four for a missed four-set,
the mean cost is below ten.

| $t$ | Lists of four-sets | Cases with triple | $k=0$ | Enlarged pools |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 0 |
| 1 | 1 | 4 | 0 | 0 |
| 2 | 4 | 55 | 0 | 0 |
| 3 | 25 | 852 | 0 | 0 |
| 4 | 263 | 17810 | 0 | 5 |
| 5 | 4771 | 511698 | 86 | 86 |
