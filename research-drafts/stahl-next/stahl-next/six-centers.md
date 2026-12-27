# Six lists of exceptions on one matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A matching lemma

Call a list of five-sets on twelve points admissible if either

* it has at most four entries, or
* all but at most one contain a fixed four-set $R$, these extensions
  are distinct, and any further entry meets $R$ in at least three
  points.

Repetitions between lists are allowed. A perfect matching retains
a five-set if it uses no edge of the matching.

**Theorem.** Some perfect matching retains at most five entries in
total from **any six admissible lists**. The same holds with three
such lists and twelve arbitrary additional entries. With one
matching edge prescribed in advance it holds with three lists and
two arbitrary additional entries.

In particular [large five-families on fourteen points](fourteen-centers.md#four-large-classes-on-one-matching)
have admissible lists of exceptions on **any** twelve points. With
five or more exceptions, either there is a common four-set or one
tail vertex accounts for all but one edge beyond the common triple.
If the chosen four-set is lost on restriction, only the possible
extra site remains.

## Counting perfect matchings

Run `leancap-run bash replay-six-centers.sh`. The proof uses
[six_centers.cpp](six_centers.cpp), with assertions enabled.
Record the distinct four-sets $R$ from lists of the second kind.
Write $t$ for their number. First use a uniform matching among
the $k$ matchings hitting each $R$ with an internal edge. One
list for each distinct $R$ has at most one extra site to count,
from the five-sets meeting $R$ at least three times. Each of the
remaining lists costs at most four sites, even if it shares its
four-set with an earlier list.

Let $m$ be the largest frequency of any five-set among those
matchings, counting how often it is retained. If
$(24-3t)m<6k$ the expectation suffices. For $t\le3$ this test
always works and proves the twelve-additional-entry assertion too.
For three lists and two additional entries impose the prescribed
edge as well. For each of the 66 choices the resulting frequencies
satisfy $(14-3t)m<6k$.

For the remaining six-list cases use the following refinements.

1. If $k=0$ then $t=6$. Use instead all matchings missing just
   one of the four-sets. That four-set has at most four retained
   extensions on each matching. Add four times the new pool size
   to the frequency bill. There is no repeated four-set here.
2. Use the maximum frequency among the allowed extra sites of
   each $R$ separately. Keep the unrestricted maximum for the
   $4(6-t)$ arbitrary sites.
3. In the one remaining case with $k>0$, remove all matchings
   retaining any site of maximum frequency. The refined frequency
   bill on the new pool is strictly below six times its size.
4. In the remaining case with $k=0$ there are 702 matchings missing
   just one four-set. If at least six entries always survive,
   the six extra sites must give at least two on average. Some
   extra site must therefore have frequency at least 234. Try all
   18 choices of four-set and such an extra site. Remove matchings
   retaining that site. On the remaining pool the other five extras
   have summed frequency bounds strictly below twice its size.

To enumerate up to relabeling, order the four-set masks increasingly
and minimize the resulting list lexicographically over ground
permutations. Every prefix is minimal for its own rows, since a
smaller prefix would improve the full list after sorting. Append
a row using the lowest possible bits within each cell of points of
equal membership in previous rows. Check minimality again. For
this check, compute the least achievable next mask among unused
rows by placing the ones first within each current block, starting
at the low bits. Branch over every row tied for this minimum,
splitting each block into its ones and zeros. This preserves every
possible choice of subsequent rows. The matching enumeration pairs
the least remaining point with each possible mate in turn.

| $t$ | Lists of distinct four-sets | No matching hits all | Basic bound | Separate frequencies | Avoid maximum | Force one extra |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 | 0 | 0 |
| 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| 2 | 4 | 0 | 4 | 0 | 0 | 0 |
| 3 | 25 | 0 | 25 | 0 | 0 | 0 |
| 4 | 263 | 0 | 261 | 1 | 1 | 0 |
| 5 | 4771 | 0 | 4766 | 5 | 0 | 0 |
| 6 | 140767 | 2 | 140733 | 33 | 0 | 1 |

## Arbitrary sites beside four or five quadruples

In the same calculation we can insist on an internal edge in
each of **four prescribed quadruples and allow eleven arbitrary
sites**, or in each of **five and allow eight sites**. Some
matching retains at most five of the sites, counting repetitions.
This strengthens the four-quadruple entry of the
[uniform table](no-surplus.md#mixed-prescriptions-on-twelve-points).

Indeed collapse repeated quadruples and use the same uniform pool
of matchings hitting them all. Its peak frequency $m$ satisfies
$11m<6k$ for at most four distinct quadruples and $8m<6k$ for
five, with just one exception. The exceptional masks on bits zero
through eleven are $15,113,402,676$. There $k=318$ and $m=186$.
Remove matchings retaining either of the two sites of frequency
186. The 72 remaining matchings have peak 32, with $11\cdot32<6\cdot72$.
This uses the [same replay](#counting-perfect-matchings).

## A triple mark at fourteen

Take a [first failure](fourteen-centers.md#result) at fourteen
points with largest weight three, in the same minimum-mass form.
We prove that the other marks consist of **four, five or six
unit marks**.

For any two points of combined weight at most four, at most
one more large class than that weight can be centered there.
Otherwise delete both points and two more classes than their
weight, all centered there. The theorem hides their exceptions
down to five incidences, contradicting [six losses](six-losses.md#theorem).
Thus the [group bound](fourteen-centers.md#a-limit-on-centers-among-ordinary-points-and-unit-marks)
also works on any group of at least two points in which all
pairwise sums of weights are at most four.

Let $a,d,i$ count points of weights three, two and one, with
$a\ge1$, $5\le z=a+d+i\le14$, $W=3a+2d+i\le16$. Take a point
$x$ of weight three. Repeat the [weight-four calculation](fourteen-centers.md#the-weight-four-calculation),
putting $q=W-3$. The required link size is now $4\cdot715+220q$.
Use the following changes in [triple_fourteen.py](triple_fourteen.py).

* The $u$ Hilton–Milner centers can carry only weights reached
  by at least six points, by [repair](repair.md#one-exception).
  Thus $u\le1$ at $z=5$ and $u\le1+i+2d\mathbf1_{a+d\ge6}$
  otherwise. Weight three is always excluded, and there are at
  least two points in the allowed group even counting just
  ordinary and unit points.
* Use the size and exception allowances without a common quadruple
  for the $p$ large classes at $x$ unless $a\ge3$. With just one
  other triple mark, [repair of the last survivor](repair.md#exceptions-through-a-common-trace)
  is possible since some leaf has weight less than three.
* Use $p\le4$ whenever there is an ordinary point, by pairing it
  with $x$. For $a=1$, on the other thirteen points $u+r\le q+1$.
  If also $d=0$, apply the group bound to the whole ground to get
  $j\ge4$ classes of size at most 550.

The remaining $(j,p,r,u)$ counts at $(a,d,i)=(1,0,4),(1,0,5),(1,0,6)$
are respectively 6, 15 and 3. There are no others. In particular
the triple mark is unique.
