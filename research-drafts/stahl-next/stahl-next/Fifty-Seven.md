# At least 57 marked deficits

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Assign arbitrary nonnegative integer weights of sum $w$ to
twelve points and take $w+3$ intersecting families of five-sets.
At each five-set count the positive part of one plus its point
weight minus its number of memberships. The sum of these
deficits, with multiplicity, is **at least 57**.

Indeed take a perfect matching retaining as few of the deficits
as possible. At most eleven retained already forces
[58](Twelve-Structure.md#nine-common-omissions-without-a-price-hypothesis).
At least thirteen on every matching gives
[57 by reconstruction](Thirteen-Cover.md#a-bound-for-thirteenfold-covers).
For a minimum of twelve we give a local obstruction and
[check all its hypotheses](#checking-the-two-local-conditions-for-marked-deficits)
at total at most 56.

## A test on the tight matchings

Let $D$ be any multiset of $L\le56$ five-sets on twelve points.
A matching retains a site if the site contains no matched pair.
Suppose the minimum retained count is twelve. Matchings attaining
twelve are **tight**. On such a matching a retained site omits
exactly one of the six pairs, called coordinates. Write $k$ for
the maximum omission count. When $k\ge10$ call that coordinate
$i$ and the $k$ occurrences the main list. A tight matching is
**pure** when $k=12$, **mixed** otherwise. A layer consists of
the ten choices of five signs at distance two from one sign word
on the five coordinates other than $i$, omitting $i$ throughout.

We use $W,S,P=3W+S$ from the
[signed counts](Simultaneous-Pairings.md#the-signed-counts) on
the full list of twelve, and $E=\sum e_{uv}$ from the
[single switches](Nine-Omissions.md#the-switch-budget).
Here $r_{uv}$ is the larger of the two removed counts and
$a_{uv}$ is the common number entering either switch on $u,v$,
so $e_{uv}=a_{uv}-r_{uv}\ge0$. Write $A$ for the number with
one full old pair. We have
$$
          4A=120+W+2E,\qquad P+6E\le24L-1188\le156.          \tag{1}
$$

**Local obstruction.** Suppose that on every tight matching
$k\ge10$, and the following hold.

1. On a mixed matching at least nine **distinct** members of a
   layer occur. If $P\le78$ a full layer occurs.
2. On a pure matching either at least nine distinct members of
   a layer occur, or all five signs and all ten two-sign products
   vary and $P+90+J>156$. Here $J\ge0$ is the
   [opposite-choice improvement](#an-extra-charge-for-forcing-a-mixed-list)
   below.

Then such a multiset cannot exist. This criterion uses only the
lists of retained sites, irrespective of how the multiset arose.

## Why a mixed list has small price

Take any mixed tight matching. On a complete layer each individual
sign splits $4+6$, and each pair product also splits $4+6$. Thus
each class on the main list has size at least three. In a switch
on $i,j$ the main list splits between the two new omissions,
both parts of size at least three. Incoming sites use both new
edges, so no omission can reach ten. Hence $e_{ij}\ge1$ at all
five central pairs.

Choose a switch removing a largest product class on each of
the ten ordinary pairs $u,v$, breaking ties by **most main
occurrences removed**. It removes at least five main occurrences.
Indeed if $z$ extras select both coordinates the number is at least
$(k-z)/2$. Four is possible only for $k=10,z=2$ and a tie at
six, with the other switch removing six main occurrences.
At least three main occurrences survive. If the result is tight,
only omission $i$ could reach ten. Thus at least five incoming
occurrences must omit $i$ for $k=10$, at least four for $k=11$.

Each such replacement has exactly one full old edge, $u$ or $v$,
and two empty ones, $i$ and the other of $u,v$. It therefore
enters at exactly one ordinary pair and also at the central pair
joining its full edge to $i$. In particular different ordinary
pairs cannot use the same replacement occurrence.

Designate $r_{ij}+1$ incoming occurrences at each central pair.
Remove from the ten ordinary pairs those with $e_{uv}>0$, then
those using at least one undesignated replacement. As in the
[capacity argument](Fifty-Five.md#a-necessary-test-without-choosing-the-signs),
the number removed is at most
$$
              \sum_{u,v\ne i,\,u<v}e_{uv}+\sum_{j\ne i}(e_{ij}-1)=E-5 .
$$
There are at most $5+4(12-k)$ designations, since each extra
selects $i$ and just four other coordinates. At $k=10$ at most
$\lfloor13/5\rfloor=2$ ordinary pairs remain, and at $k=11$ at
most $\lfloor9/4\rfloor=2$ remain. Thus $E\ge13$ in either case,
forcing $P\le78$ by (1).

## A full layer forces too many other sites

We now know a whole layer is present. Fix its center at zero
and $i=5$, using coordinates $0,\ldots,5$. Try all 18,528
unordered multisets of two further sites on this matching.
The [mixed-list check](mixed_lists.py) finds exactly twenty
mixed lists with $P\le78$. All have $k=10$, $W=8$, $S=36$.
The two extras omit the same ordinary coordinate. If it is
coordinate zero their two binary words, with that bit set to
zero and coordinate $j$ of weight $2^j$, are
$$
                  (0,30),\ (0,32),\ (30,62),\ (32,62).
$$
In particular $r_{ij}\le1$ on every central pair. This same
description applies to **every** mixed tight matching.

At an ordinary pair the two incident capacities $r_{iu}+1$
and $r_{iv}+1$ now sum to at most four, short of the five
required. The preceding deletion argument leaves no pairs.
Thus $E\ge15$. Since $W=8$, (1) makes $E$ even. It follows
that $E=16$, $L=56$ and equality holds throughout the
[simultaneous comparison](Simultaneous-Pairings.md#proof-by-two-opposite-choices).

For every partition of the six coordinates into three pairs,
re-pair across all three blocks. Among the eight choices of
signs, minimize the sum of the original survivor counts on a
choice and its simultaneous opposite. **Both new matchings
are tight for every minimizing choice.** Indeed any of the
minimizers can be used in the equality proof of (1). The
contribution from outside the original twelve to an opposite
sum is independent of the choice within this partition, and
both new totals are at least twelve.

For each of the twenty starting lists there are 24 minimizing
choices with exactly three original survivors, counting each
choice separately. These three survivors use at least two
omissions, forcing the new list to be mixed. To check this
and all subsequent counts, the script encodes a site by its
twelve-bit incidence vector. For a block $u,v$ and sign bit
$s$ the new pairs join end $d$ of $u$ to end $1\oplus d\oplus s$
of $v$. For each new matching:

* Choose its main omission among those of the three survivors,
  since at most two are extras.
* Try every center on the other five coordinates and all twenty
  cheap pairs at that center. These pairs include both labelings
  of the ends of the omitted coordinate. Keep exactly the lists
  whose intersection with the sites retained by the old matching
  equals the three original survivors. This equality is necessary
  since the old list is complete.

In every one of these tests exactly two lists are possible.
Adjoin their **intersection** to the original twelve, taking
the union over all 24 tests. This forces 108 distinct sites
for ten starting lists and 120 for the other ten. Both exceed
56. Thus every tight matching is pure.

## An extra charge for forcing a mixed list

Now fix a pure tight matching. For a partition $G$ into three
blocks let $n(t)$ count the original survivors under the
simultaneous sign choice $t$. Let $b(t)$ be one if they use
more than one new omission, zero otherwise. The full new
count is at least $12+b(t)$ by purity of all tight matchings.
Define
$$
 z(t)=n(t)+n(-t),\qquad
 J=2\sum_G\left(\min_t z(t)
             -\min_t(z(t)-b(t)-b(-t))\right).              \tag{2}
$$
This gives
$$
                           P+6E+J\le156.                   \tag{3}
$$
Indeed for each partition the sum of the two outside counts
is independent of $t$. Its lower bound $24-\min z$ increases
by the difference inside (2), using the improved lower bound
on the two new totals. The simultaneous argument averages the
two choices and multiplies by four, giving the factor two in
(2). The identity for $4A$ in (1) is unchanged.

To compute (2), pair $i$ with $j$ and split the main list by
the two product bits on the remaining blocks. The four bin
sizes are the possible $n(t)$, opposite bins obtained by
complementing both bits. The test $b(t)=1$ is exactly that
both signs at $j$ occur in the bin. If all signs and all
two-sign products vary, the single switches give $E\ge15$ by the same
capacity argument.

* At $i,j$ both new omissions already occur.
* On an ordinary pair both product classes are nonempty.
  At a largest-class switch at least one original site
  survives omitting $i$. If the result is tight, the
  replacements must all omit $i$ too. Such a replacement
  uses a unit of capacity at one of the two incident
  central pairs, where $r_{ij}=0$.

Thus all five central pairs cost at least one. Designate
one occurrence at each. Since a largest ordinary class has
at least six occurrences, no ordinary pair could survive
the deletion test using only its two incident designations.
This proves $E\ge15$. Consequently (3) excludes the second
alternative in condition 2 of the local obstruction.

## Nine sites on a pure layer

It remains to exclude nine distinct members of a layer on a
pure tight matching $M$, under the hypothesis that every tight
matching is pure. Call these nine known occurrences $H$.
There are exactly three additional occurrences retained by
$M$ and at most 44 outside. The nine sites may be normalized to
the layer of [the price checker](pure_prices.py) minus
$\{0,1,7,8,9\}$, since permutations of the five coordinates
are transitive on layer members.

Use the [37 integer rows](pure_prices.txt). A row specifies
a matching $X$ by six consecutive pairs in hexadecimal point
labels, a price $p$ and optional bonuses $b_j$ for its edges
numbered from zero. Charge each additional occurrence retained
by $X$ the amount $p+b_j$ for its **unique** omitted edge $j$.
Other occurrences pay nothing. Let $h$ known occurrences be
retained by $X$. The total price from $D-H$ is at least the
minimum of the following options.

* If $X$ is not tight, it retains at least $13-h$ additional
  occurrences, giving $(13-h)p$.
* For each $j$ omitted by **all** $h$ retained known occurrences,
  allow $(12-h)(p+b_j)$. Indeed if $X$ is tight it has a
  common omission for all twelve. When $h=0$ allow all six
  options.

Add these minima and sum over the 24 symmetries preserving the
missing layer site, namely $S_2\times S_3$ on the five
coordinates and either interchange of the ends of the omitted
edge. This gives a lower bound of $1\,304\,457\,888$.
The largest total price of a single site retained by $M$ is
$78\,985\,842$ and that of a site outside is $24\,000\,018$.
The checker sums prices on each site orbit and multiplies by
the stabilizer size. Hence the lower bound exceeds the maximum
available by
$$
  1\,304\,457\,888-3\cdot78\,985\,842-44\cdot24\,000\,018
                     =11\,499\,570 .
$$
This finishes the local obstruction for arbitrary integral
multiplicities. Only the integer inequalities are needed.

~~~sh
python3 -B pure_prices.py
leancap-run python3 -B mixed_lists.py
~~~

## Checking the two local conditions for marked deficits

Use the [sign-budget split](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget)
and [the twelve-loss classification](Twelve-Structure.md#nine-common-omissions-without-a-price-hypothesis).
The latter gives $k\ge10$ by (1). We need the actual orientations
of the sites because a Hamming layer is not invariant under
reversing an individual site.

In [the sign checker](twelve_deficits.cpp) use the option
`ORIENTED_TWELVE` with both budgets. There is no omission
upper bound below twelve, no price cap and no deduction for
a single active direction. The equality pass can skip a target
if **every** direction has total capacity $\sum_e |T_i H(e)|$
below ten, using one representative of each opposite edge pair,
since equality puts at most that many deficits there. Skip
final equality lists with $k<10$ as well. For the slack pass
keep all reductions of total at most twelve without filtering.

For the orientation, at an edge represented by $x$ the cap is
$D_e-1-T_iH(e)$ and at the antipode it is $D_e-1+T_iH(e)$,
by [the opposite demands](five-losses.md#the-cube-budget).
The checker orders the two counts by decreasing cap. Its
output applies the **same** global antipodal map to all sites,
so when $T_iH(e)>0$ the first count **belongs to the antipode**
and is **printed on $x$**. When $T_iH(e)<0$ it belongs to $x$
and is printed on its antipode. Reversing all six pairs at once
carries each layer to the layer with complemented center and
preserves all tests. At a tie the two lower bounds agree. The symmetry reductions
of [the sign enumeration](ten-losses.md#matching-the-nonlinear-part)
also preserve the test, since they simultaneously permute
coordinates and flip ends. The sign output is $k,P,W,S$
followed by the sites $64i+x$ with bit $i$ cleared.
The [list checker](oriented_lists.py) reevaluates the
price, counts distinct layer members and computes (2).

In the slack pass all 27,813 reductions have length at least
ten. Every shorter-than-twelve list contains a complete layer
and therefore so does any extension to twelve. This works
because the [payment reductions](Twelve-Deficits.md#slack)
give componentwise lower bounds even at the individual sites.
The other lists have length twelve and are therefore exact.
The 210 lists with $k<10$ have $P>156$, as required.
The remaining full lists pass the two conditions, allowing
$P>156$ as an immediate exclusion.

At equality the sign search gives 13,720 reductions. Of these
12,378 have $k\ge10$ and all pass. The structural theorem already
excludes the rest at this total. The two passes therefore give
the stated hypotheses at **every** tight matching, completing
the proof.

| Oriented list check | Slack | Equality |
|---|---:|---:|
| Short with a full layer | 3,404 | 0 |
| Maximum omission below ten, price above 156 | 210 | 0 |
| Mixed with nine or more layer members and price above 78 | 5,376 | 4,448 |
| Mixed with a full layer and price at most 78 | 38 | 33 |
| Pure with nine or more layer members | 18,702 | 7,869 |
| Other pure, excluded by $P+90$ | 83 | 0 |
| Other pure, needing the opposite-choice improvement | 0 | 28 |
| **Total reported** | **27,813** | **12,378** |

The 28 lists in the penultimate row explain why it matters
whether a minimizing opposite choice forces a mixed matching.

## Replay

Compile in this folder with assertions enabled. Keep the
list output separate from the queue diagnostics. The two
summary counts of reported lists must match the line counts
before applying the Python checks.

| Sign budget | Orbits | Nodes | Sums | Allocations | Reductions | Reported |
|---|---:|---:|---:|---:|---:|---:|
| Slack | 12,400 | 2,885,338,833 | 5,794,830 | 267,437,201 | 27,813 | 27,813 |
| Equality | 33,888 | 47,013,694,144 | 43,741,161 | 1,786,032,077 | 13,720 | 12,378 |

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DORIENTED_TWELVE -DRELAXED_TWELVE twelve_deficits.cpp -o /tmp/marked-slack
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DORIENTED_TWELVE twelve_deficits.cpp -o /tmp/marked-equal
leancap-run sh -c '/tmp/marked-slack 2>/tmp/marked-slack.lst'
leancap-run sh -c '/tmp/marked-equal 2>/tmp/marked-equal.lst'
leancap-run python3 -B oriented_lists.py /tmp/marked-slack.lst /tmp/marked-equal.lst
~~~
