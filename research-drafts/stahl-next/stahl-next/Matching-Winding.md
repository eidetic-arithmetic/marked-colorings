# Repair winding separately at every matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The weighted bound

Partially color the five-sets of twelve points by three colors,
different on disjoint sites. Let $M$ be the misses. Choose any
[closed collection $G$ of private transitions](Winding-Deletion.md#the-bound-on-the-remaining-misses),
possibly empty. At a miss $C$ join two exterior points $i,j$
in $H_C$ if the other five exterior points are colored. Write
$d_C(ij)$ for the [colored incidence bit](Winding-Deletion.md#the-incidence-test)
on this edge.

For each of the 21 exterior pairs $ij$, make a list of bits.

* Include $d_C(ij)$ if $ij\in H_C$.
* For each common neighbor $q$ in $H_C$, include
  $d_C(iq)+d_C(jq)$.

Take the smaller of the counts of zeros and ones, using zero
on the empty list. Write $w(C)$ for the sum of these 21 minima.
When all $C+i$ contain a colored site, choose a color $a_i$ from
one. Equivalently take the first entry to be zero when present,
and for each common neighbor use the indicator that $a_i,a_j,a_q$
are all different. Indeed the two lists differ by a constant
bit on each pair, by [the split calculation](Winding-Deletion.md#the-incidence-test).
In general choose the colored-site incidence bits as in that
reference, which permits blank six-sets.

**Either a component of $G$ already gives at least 90 misses or**
$$
              21|M|+\sum_{C\in M\setminus G} w(C)
                    \ \ge\ \frac{21\cdot33}{8}b_6
                    \ \ge\ 2425.5.                          \tag{1}
$$
Here $b_6\ge28$ is the [cube bound](Curl-Pressure.md#result).
In particular $w(C)\le6$ outside $G$ suffices for 90 misses,
since $27\cdot89=2403$. See [the row transfer](Winding-Rows.md#seven-disjoint-partners)
for a version charging the opposite endpoint as well.

**Suppose every six-set contains a colored site, every active
miss has a private face, and each inactive miss has at most five
disjoint misses or has a point in all of them. Then there are
at least 90 misses.** Indeed take all active misses as $G$.
At an inactive miss the common-neighbor entries at a labeled pair
are zero in the color version, since a rainbow of vertex colors
would force a rainbow triangle of edge labels. If the closed-walk
test passes then $w(C)=0$. This includes the common-point case
by coning to that point. Otherwise by the
[two-star theorem](Opposite-Stars.md#the-only-shape-at-the-threshold)
the five missing pairs form two stars covering the seven points.
All inconsistent walks disappear upon deleting the edge between
the centers. At any missing pair the two-step paths through common
neighbors therefore agree in parity except possibly for the path
through the other center. This gives $w(C)\le5$ with **no limit
on the number of failures or on the number of different colored
sites carrying them**.

## Repair at an omitted pair

Assume no component of $G$ has odd parity. In the
[private erasure argument](Winding-Deletion.md#erasing-the-private-transitions)
choose incidence bits freely at misses outside $G$. After erasing
the private transitions we have an odd kernel graph $R$.
There are no edges between colored sites or from $G$ to colored
sites. The bit on a pair of a miss $C\notin G$ and a colored site
with unused pair $ij$ is $d_C(ij)+x_{C,i}+x_{C,j}$.

Fix a perfect matching and identify the retained sites with cube
edges. Initially mark the retained misses. At a retained miss
$C\notin G$ let $ij$ be the one ground pair omitted by $C$.
Choose the bit $x_{C,i}+x_{C,j}$ to be a majority on the list
for this pair, breaking ties arbitrarily. This can be done
separately at every retained miss. The graph $R$ is allowed to
depend on the matching.

For each disagreement with that majority spend one more mark.

* For a disagreement on the single-edge entry mark the opposite
  colored site, as required for the pair test.
* For a disagreement at a common neighbor $q$, consider the
  matching pair of $q$. Its other point is in $C$. In the
  [two-by-two table](Matching-Squares.md#proof) for this pair
  and $ij$, one row is $C$. Both columns are colored, namely
  the sites opposite $C$ with unused pairs $iq,jq$. Mark one
  of them, arbitrarily.

These marks suffice. Indeed a nonzero square test is the sum
of its table. If no column is marked, both columns are colored.
Any row at a colored site or in $G$ has sum zero, and a row at
any other miss has sum $d_C(iq)+d_C(jq)+x_{C,i}+x_{C,j}$.
A nonzero such sum already paid for a column. The same argument
after transposition gives a marked row. Thus the two support
tests on the cube hold, with no requirement to retain every
edge of $R$ separately.

A given miss is retained with probability $8/33$. Conditional
on retention its omitted pair is uniform on the 21 exterior
pairs by symmetry. Averaging the resulting upper bound on the
number of marks proves (1).
