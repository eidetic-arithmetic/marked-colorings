# A total of 57 forces minimum retention thirteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

On twelve points give each point a nonnegative integral weight
and take three more intersecting families of five-sets than the
sum of the weights. Count the missing memberships at a five-set
against demand one plus the weight in that set, with multiplicity.
If the total is **57**, every perfect matching retains at least
thirteen occurrences, and some matching retaining exactly thirteen
has **at most nine omitting any one edge**. A site is retained
if it contains no matched pair.

In particular if any matching retains at most twelve, the total
is **at least 58**. The [previous bound](Fifty-Seven.md#the-bound)
gives 57, and [eleven or fewer](Twelve-Structure.md#nine-common-omissions-without-a-price-hypothesis)
already gives 58. We exclude minimum twelve at 57. The average
$57\cdot8/33<14$ and the [two switch arguments](#thirteen-retained)
then give the theorem.

## Which lists have to be priced

Call the matchings attaining the minimum $m$ tight. On any
one of them write $k$ for the maximum omission count, $i$ for a
most omitted edge, and call the $k$ occurrences omitting it the
main list. Use the [single switch excesses](Nine-Omissions.md#the-switch-budget)
$e_{uv}$, their sum $E$ and the [signed counts](Simultaneous-Pairings.md#the-signed-counts)
$P=3W+S$. Counting the entering occurrences gives
$4A=10m+W+2E$ for the number $A$ having one full old edge, so
$$
                        P+6E\le 24\cdot57-99m.
$$

Take $m=12$, with right hand side 180. As in the
[oriented enumeration](Fifty-Seven.md#checking-the-two-local-conditions-for-marked-deficits)
a layer consists of the ten choices at distance two from a
specified sign word on the five other axes. The
[checks below](#replay) use all three parts of the list enumeration.

* If $k<10$, then $k=9$, $P=168$, the other counts are
  $1,1,1,0,0$ and all nine main sites are distinct members of
  a layer. Each of the five signs occurs both ways at least
  three times. Switching $i$ with any $j$ puts at most six
  main occurrences at each new omission. At most one extra
  can join them and incoming sites use both new edges. In a
  tight result all unchanged omissions together have size at
  most three, since the nine main occurrences survive. This
  would give $k<9$ on that matching, impossible by the same
  enumeration. Thus each of the five switches costs at least
  one, contradicting $E\le2$.
* Every mixed tight list ($k=10,11$) contains at least nine
  distinct members of a layer. The [capacity proof](Fifty-Seven.md#why-a-mixed-list-has-small-price)
  now applies verbatim through $E\ge13$. It uses only that
  every tight matching has $k\ge10$ and that the main signs
  and pair products split with both parts of size at least
  three. Thus $P\le102$. At this price the list check gives a
  **whole** layer when $k=10$.
* We will first exclude all mixed lists. Subsequently every
  tight list is pure ($k=12$). A pure list containing a whole
  layer has all signs and pair products varying, hence
  [costs at least fifteen switches](Fifty-Seven.md#an-extra-charge-for-forcing-a-mixed-list).
  Thus it has $P\le90$. For pure lists without a whole layer
  we simply keep the bound 180.

The last two steps are ordered. When testing a mixed list we
allow an arbitrary pure tight list on any other matching.

## Charging the occurrences still needed at a common omission

Fix the complete retained list $F$ on an old matching $M$.
There are only 45 occurrences outside it, all on the 600 sites
not retained by $M$. For a new matching $X$ let $h$ count the
occurrences of $F$ it retains, and $h_j$ the number of these
omitting edge $j$ of $X$. A site retained by both matchings
and absent from $F$ is forbidden on $X$.

Build a set $C$ of possible main edges for a tight $X$ with a
lower bound $d_j$ on the number of **outside** occurrences
that would have to omit $j$. Admit $j$ for each applicable
test and take the least applicable bound.

| Possible type on $X$ | Necessary test | Bound |
|---|---|---:|
| Pure | $h_j=h$ | $12-h_j$ |
| Eleven main | $h-h_j\le1$ and a layer at $j$ has at most one forbidden member and at least $h-3$ distinct members in $F$ | $(11-h_j)_+$ |
| Ten main | $h-h_j\le2$ and a layer at $j$ has no forbidden members and at least $h-2$ distinct members in $F$ | $(10-h_j)_+$ |

Indeed in the second row at least nine distinct layer members
are required, and only $12-h$ more occurrences are available
on a tight $X$. In the last row all ten are required. In the
pure phase use only the first row.

Write $n$ for the number of outside occurrences retained by $X$
and $n_C$ for those among them omitting an edge of $C$. We have
$$
 n\ge 13-h-\mathbf 1_{C\ne\varnothing},\qquad
 d n+n_C\ge d(13-h)\quad
     (C\ne\varnothing,\ d=\min_{j\in C}d_j).
$$
For the second inequality, either $n\ge13-h$ or $n=12-h$
and at least $d$ of these new occurrences must help supply
a main omission. In particular the second inequality charges
only the occurrences that can actually help in this last case.

Add these inequalities with nonnegative integer multipliers.
Let $B$ be the resulting right side and $p_y$ the coefficient
on an outside site $y$. Average over symmetries preserving
both $M$ and the multiset $F$. For every orbit $O$ of outside
sites the [integer checker](twelve_prices.py) verifies
$$
                       B|O|>45\sum_{y\in O}p_y.
$$
Indeed after averaging the right side stays fixed and every
site in $O$ has coefficient $\sum_{y\in O}p_y/|O|$. With
only 45 occurrences these inequalities are impossible.

| Phase | Lists priced | Weighted rows | Least lower bound on outside occurrences |
|---|---:|---:|---:|
| Mixed | 60 | 3,374 | $150925822/3333333$ |
| Pure | 31 | 758 | $2708956098/60000023$ |

Both fractions exceed 45. Thus neither kind of tight matching
is possible, as claimed.

## Thirteen retained

This last argument works for **any** multiset of 57 five-sets
with minimum thirteen. Minimize $k$ among tight matchings and
suppose $k\ge11$. Write $b=13-k\le2$ and $b_j$ for the number
of extras omitting $j\ne i$. Now $P+6E\le81$. We have
$S\ge15$ since the sum of the three signed counts in each
partition is odd. Also $W\ge6$ since a pair of axes with
omission counts of the same parity has an odd two-sign count,
and there are at least six such pairs. In particular $W\le22$.

Use the [forced axes and designation argument](Fifty-Five.md#a-necessary-test-without-choosing-the-signs)
with threshold $k$. An ordinary axis $j$ is forced if some
largest-class switch on $i,j$ puts fewer than $k$ occurrences
at each new omission. Such an axis contributes at least one
to $E$. At any unforced axis the minority main sign occurs
at most $b_j$ times. For two unforced axes $u,v$ this yields
$$
 |w_{uv}|\ \ge\ k-2(b_u+b_v)-(b-b_u-b_v)
                = k-b-b_u-b_v .
$$
Three unforced axes would give $W\ge3(k-b)-2b\ge23$.
Thus the number $a$ of forced axes is at least three.

Count the ordinary pairs $u,v$ for which a switch removing a
largest product class leaves more than $b$ main occurrences.
Their number $N$ is at least $10-W/5$, since each failure
gives $|w_{uv}|\ge k-3b\ge5$. On each counted pair the
chosen switch removes at least $(k-b)/2$, hence at least five
main occurrences. When $e_{uv}=0$ the new matching is tight,
and only $i$ can reach $k$. At least five replacements must
therefore omit $i$. Each is incoming on this one ordinary pair
and also on one incident central pair.

On each central pair designate the larger removed count plus
one if forced, the larger removed count otherwise. Their sum
is at most $4b+a$ as each extra selects four ordinary axes.
Discard counted pairs with positive excess and those needing
an undesignated replacement. At most $E-a$ are discarded,
since each undesignated replacement is used at most once.
The others need five distinct designations apiece. Thus
$$
 E\ \ge\ N+a-\lfloor(4b+a)/5\rfloor
      \ \ge\ 11-W/5.
$$
Consequently $P+6E\ge81+9W/5>81$, a contradiction.

## Excluding ten common omissions

In fact for every multiset in the last section the minimum of
$k$ is **at most nine**. Assume $k=10$, so $b=3$. Write
$E_i=\sum_{j\ne i}e_{ij}$ and $V=\sum_{j\ne i}|w_{ij}|$.
Four unforced axes would give $W\ge6(10-3)-3\cdot3=33$
by the same unforced-pair estimate. Thus $E_i\ge2$.

For each ordinary pair $u,v$ put $s=b_u+b_v$ and let $I_{uv}$
be one if some largest-class switch leaves more than three main
occurrences, zero otherwise. The $3-s$ extras selecting both
axes have a signed product sum $v_{uv}$. If $I_{uv}=0$ a
largest-class switch removes at least seven main occurrences,
so $|w_{uv}|\ge4-|v_{uv}|\ge1+s$. Also
$|w_{uv}|\equiv13-s\pmod 2$. Hence

$$
 \begin{array}{c|rrrr}
 s&0&1&2&3\\ \hline
 |w_{uv}|+2I_{uv}\ \text{at least}&1&2&3&2
 \end{array}
$$

Write $Q$ for the sum of these ten left sides. Whenever
$I_{uv}=1$ and $e_{uv}=0$ the indicated tight result must
replace at least $\lceil(10-(3-s))/2\rceil\ge4$ main
occurrences at omission $i$. The replacements are disjoint
across ordinary pairs and are incoming to central pairs as
well. The total central supply is $6+V/2+E_i$, since the
three extras select four ordinary axes each. Therefore
$$
 W+2E\ \ge\
 V+Q+2E_i-2\left\lfloor\frac{6+V/2+E_i}{4}\right\rfloor.        \tag{1}
$$
Indeed $\sum I_{uv}$ is at most $E-E_i$ plus the floor.
The right hand side is nondecreasing in $E_i$ and in the
even number $V$. Each $w_{ij}$ has parity $3-b_j$. This
gives the following table, using $E_i\ge2$.

| Positive $b_j$ | Least $V$ by parity | Lower bound on $Q$ | Lower bound on $W+2E$ |
|---|---:|---:|---:|
| $2,1$ | 4 | 20 | 24 |
| $1,1,1$ | 2 | 22 | 24 |
| $3$ | 4 | 14 | 18 |

Since $3(W+2E)+S\le81$ and $S\ge15$, only the last row
remains. All three extras omit the same axis $j$. On each
of the four remaining ordinary axes take the triple of signs
chosen by the extras, modulo simultaneous negation of the
triple. If two axes give different triples up to sign,
$|v_{uv}|=1$ there, so the entry 1 in the first column of the
small table improves to 3. Any nonconstant assignment of
classes to four axes differs on at least three pairs.
This adds at least six to $Q$, again impossible.

After flipping axes we can therefore assume all four triples
are identical. The six $v_{uv}$ on these axes all equal 3.
For such a pair let $p=w_{uv}-3$ be the main product sum.
Cost $|w_{uv}|+2I_{uv}=1$ requires $p\le-4$, and cost at most
three requires $p\le-2$. Indeed at $p=-2$ or $0$ the largest
class is positive and removes only four or five main occurrences.

If $Q\le16$, the six odd costs are all one except possibly a
single three, so the sum of the six main products is at most
$-22$. On each main occurrence their sum is
$((x_1+x_2+x_3+x_4)^2-4)/2\ge-2$ for its four signs $x_a$.
Ten occurrences cannot give less than $-20$. Thus $Q\ge18$
by parity. For $E_i\ge3$ this already gives $W+2E\ge24$ in
(1). For $E_i=2$ at least two of these four axes are unforced.
Since no extra omits either, both have constant main sign.
Their pair has $|w_{uv}|\ge7$, raising $Q$ from at least
14 to at least 20. Again (1) gives at least 24.

## Replay

First generate the two [oriented files](Fifty-Seven.md#replay).
For the remaining equality lists use the
[unrestricted price test with maximum omission nine](Twelve-Structure.md#testing-the-unrestricted-price)
with the very same orientation output. From this folder run

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DORIENTED_NINE twelve_deficits.cpp -o /tmp/marked-nine
leancap-run sh -c '/tmp/marked-nine 2>/tmp/marked-nine.lst'
leancap-run python3 -B twelve_prices.py /tmp/marked-slack.lst /tmp/marked-equal.lst /tmp/marked-nine.lst
~~~

The third run has 33,888 orbits, 20,446,461,568 nodes,
40,583,741 sums, 1,754,904,827 allocations and 10,903
reductions, of which 1,483 are reported. The exact replay
uses Python 3.10 or later with assertions enabled. A second
run using the sources at `b55a79fd3` reproduced the third
file byte for byte. With the two earlier files the checker
verified 3,374 mixed and 758 pure rows. The minimum bounds
were $150925822/3333333$ and $2708956098/60000023$ respectively,
both strictly above 45.

| Input | Short | Nine | Mixed | Pure |
|---|---:|---:|---:|---:|
| Slack | 3,404 | 210 | 5,414 | 18,785 |
| Equality at ten or more | 0 | 0 | 4,481 | 7,897 |
| Equality through nine | 0 | 1,483 | 0 | 0 |

Each short reduction contains a whole layer, which persists
under extension. To include **all** lists with a whole layer,
normalize its center to zero and its omission to five and
append any two of the 192 sites with repetition. Keep the
appropriate price cutoff from the first section. Add all
remaining complete lists meeting the cutoffs, moving their main
axis to five. This gives 3,050 distinct inputs before the final
symmetries. The checker verifies coverage by taking all $5!$
ordinary permutations and all 64 flips of each priced list.

In [the certificate file](twelve_prices.txt) an F line starts
a block with the [twelve site codes](Fifty-Seven.md#checking-the-two-local-conditions-for-marked-deficits).
Each subsequent row is an index and a positive integer weight.
Index $m$ from zero through 10,394 uses the first inequality
on matching $m$. Add 10,395 to use the second. Matchings
are enumerated by pairing the least unused point with each
larger unused point in increasing order, recursively. The
linear programs used to find weights play no role in checking
the proof.
