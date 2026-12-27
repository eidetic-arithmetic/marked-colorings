# Two-color stability through 198 misses outside a pair

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Let red and blue be intersecting families of five-sets on twelve
points. Fix any two points $a,b$. Suppose red and blue together
miss at most **198** sites among the 672 sites not containing
both points. Then one of these **full families** has intersecting
traces on at most seven points.

Consequently, adding any third intersecting family still leaves
at least **90** sites uncovered, by the
[seven-point theorem](Seven-Point-Traces.md#the-result).
If three families together miss $m\le89$, then for every color
and pair $ab$ the number $t$ of sites exclusive to that color
outside the layer containing both points satisfies
$$
                   t\ge199-m+m_{ab}\ge110+m_{ab},
$$
where $m_{ab}$ counts all misses containing both points. Indeed,
erasing that color leaves $m-m_{ab}+t$ misses outside this layer.

This covers the first four possible two-color totals, starting
with the [minimum of 195](Pair-Frontier.md#theorem).
The [equality classification](Pair-Inverse.md#equality-and-the-price-of-a-third-color)
gives the stronger sharp bound of 105 total misses at the minimum.

## Two alternatives after shifting

Write $V$ for the ten ordinary points other than $a,b$. For
now keep only the three layers of ordinary sites in $V$ and
extensions of four-sets of $V$ by $a$ or $b$. Our hypothesis
is coverage of at least 474 sites there. Apply opposite shifts
within $V$ until both families are shifted. Coverage never
decreases, so the hypothesis holds at every step.

The [checker](pair_near.cpp) proves that in the shifted pair
one of the following holds.

1. On both extension layers one color, say red, uses only
   four-sets with a majority of the first three points $T$
   in its order.
2. On both extension layers red uses only four-sets through
   its first point $x$, and blue only four-sets through its
   own first point $y$. In particular $x\ne y$.

There are three failure conditions, one for each color in
the first alternative and one for the second alternative.
For each, keep the surviving extension vertices of the
[shift graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem)
violating the condition's desired containment and having no
other such descendant. These lists have sizes two, two and four.
If all three containments fail then one vertex of each list
occurs in the shifted pair.

For each of the 16 triples, take all descendants of the three
vertices. Count the distinct underlying sites once each, say
$c$ sites. Delete both copies of those sites and all same-color
conflicts of the three vertices. As in the
[equality calculation](Pair-Inverse.md#the-shifted-calculation),
the other covered sites would supply an independent set of size
at least $474-c$ in the remaining graph. The routine
`alternatives` excludes this in all 16 tests.

## Two small connectivity facts

Join two copies of the $k$-sets of a $(k+4)$-set by disjointness,
using edges between the two copies only. The following simultaneous
deletions still leave a connected graph.

* For $k=2$, delete at most four vertices on each side.
* For $k=3$, delete at most two vertices on each side.

The routine `connectivity` checks both statements by traversing
the remaining graph for all deletion sets of the indicated maximum
sizes independently on both sides. It enumerates deletions by
appending indices in increasing order. Smaller deletions follow
by adding vertices back, as the original degrees six and four
exceed the respective deletion bounds.

For triples the second statement also holds on eight points.
Restrict to each seven-set. These connected subgraphs cover
all remaining vertices and intersect pairwise, since there are
20 triples on the six common points.

The purpose of these facts is to reverse ordinary shifts.
For the two transposed points, in any fiber where a color uses
just one site, its trace is the site with the transposed point
removed. The trace was also single in that color before the
shift. **Disjoint singleton traces of the same color must have
chosen the same transposed point before the shift**, since
otherwise the sites would have been disjoint.

## Estimates assuming majority containment

Suppose only that red on both extension layers lies in the
majority on some triple $T$, and that coverage is at least
474. No global shifting assumption is needed. Put $O=V-T$.

**Omissions.** For each pair $P$ of $T$ and either extension
point $\ell$, at most four of the 21 sites
$$
                    \ell+P+Q,\qquad Q\in\binom O2
$$
are absent from red. Shift within $P$ and $O$ with red moving
towards the beginning, fixing every other point. The number
absent from the block does not change. If at least five are
absent, the absent sets contain an upward closed list of five
in the order towards later positions. For instance remove
minimal elements from the absent list until five remain.
The routine `omission_bound` tests each five-element list
closed in that direction, imposing the extension containment
on red and forbidding the list in red. The graph excludes
coverage of 474 in all three such tests.

**Ordinary exceptions.** Every ordinary red site using fewer
than two points of $T$ consists of one point of $T$ and four
points of $O$. All these exceptions have the **same** outside
four-set.

The first test in `ordinary_tests` excludes an ordinary red
site wholly in $O$. Fix its five points as a part and shift
separately in $T$, this part, the other two outside points
and the pair $ab$. Remove from red every site disjoint from
the specified site.

For exceptions with the same point of $T$, two different
outside four-sets would violate the omission bound. Each
forbids all three pairs from its complement in $O$ in the
block indexed by the other two points of $T$. Two different
triples in $O$ together contain at least five pairs.

If exceptions with different points of $T$ have different
outside four-sets, choose $z$ in the first outside four-set
and not the second. Fix $z$ and the three points of $T$
individually and shift within $O-\{z\}$ and the pair $ab$.
The first exception now forces one with $z$ and the first
three points of the six-set, and the second one with its
first four points, each retaining its own point of $T$.
The next test removes from red all sites disjoint from either
of these forced members. It again excludes coverage of 474.

**Ordinary witnesses for a swap.** For any $t\in T$ and
$y\in O$ there are at least eight ordinary red sites of the form
$$
              t+e+R,\qquad e\in T-\{t\},\quad
                    R\in\binom{O-\{y\}}3.
$$
If there were at most seven, remove them from red. The
remaining coverage would be at least 467. Fix $t,y$ separately
and shift within the remainder of each of $T,O$ and within
the pair $ab$. The third test forbids the whole displayed
list in red and excludes coverage of 467.

**The fourth layer.** If the pair of families on the three
layers extends to a full pair, red may use only sites containing
at least two points of $T$ on the fourth layer too. Otherwise
fix a red $ab+J$ with $J$ a triple of ordinary points using
zero or one point of $T$. Partition $V$ by membership in
$J,T$ and shift within these parts and the pair $ab$.
The last two tests forbid the ordinary red sites disjoint from
$J$ and exclude coverage of 474.

All tests in this section keep the red extension containment
throughout. In each graph test the prescribed absences in
red are closed under moving towards later positions. For the
two shifted exceptions, this also follows since each prescribed
member is an initial segment in each part. Thus the deleted
vertices are ancestor sets, so the
[branching rule](Seven-Point-Traces.md#branching-by-whole-families-of-shifts)
applies directly.

## Reversing shifts in the majority alternative

Suppose the extension containment in $T$ holds after an ordinary
shift. A transposition within $T$ or within $O$ preserves this
containment upon reversal. For a transposition of $t\in T$
and $y\in O$, consider the red singleton traces
$$
           \{\ell,e\}\cup P,\qquad \ell\in\{a,b\},\quad
           e\in T-\{t\},\quad P\in\binom{O-\{y\}}2.
$$
These are precisely the extension fibers where reversing a
choice could move red out of the majority. For each $\ell,e$
at most four pairs are absent by the omission bound. Connect
traces with opposite extension points, different $e$ and
disjoint pairs. They are disjoint as traces. The two ways
of pairing the extension points with the two choices of $e$
give two connected graphs by the rank-two connectivity fact.

To join the graphs take the eight or more ordinary witnesses
above. At most two have a red counterpart using $y$ in place
of $t$, since such a counterpart is an ordinary exception
and the outside four-set is fixed. Among the remaining
singleton traces $\{e\}\cup R$, we need one with a disjoint
extension trace on each layer, using the other point of
$T-\{t\}$. On a specified layer, failure means all three
pairs in $(O-\{y\})-R$ are absent from the corresponding list.
At most one such triple can occur for each $e$ and layer,
because two distinct triples together use at least five pairs.
There are at most four failures in total, so a joining trace
exists.

All the displayed extension choices therefore agree before
the shift. In the predecessor the containment holds either
with $T$ itself or with $t$ replaced by $y$. This argument
can be repeated since every intermediate coverage is at least
474. For the original pair, the estimates on ordinary and
fourth-layer exceptions now apply. Use $T$ together with
the common outside four-set of the exceptions if any.
Two majority sites meet in $T$, and every exceptional site
lies entirely in the chosen support. Hence red has intersecting
traces on at most seven points.

## Reversing shifts in the star alternative

Suppose red extensions use $x$ and blue extensions use $y\ne x$.
Again assume only that the three layers have coverage at least
474. Write $W=V-\{x,y\}$. The full stars at $x,y$ cover 476
sites in the three layers. Let $L$ count their sites uncovered by
the actual pair. The only new sites outside the stars are ordinary
five-sets of $W$. Let $q$ count the distinct new sites and $E$
count their memberships in red and blue, with multiplicities.
Then $L\le 2+q$.

Each red membership of a new site $U$ forbids both extensions
of $x+(W-U)$. Neither can be blue. Similarly each new blue
membership forbids both extensions of $y+(W-U)$. These losses
are distinct, so $2E\le L\le 2+q$. Thus $E\le2$, $L\le4$,
and on each extension layer at most two full-star sites are
lost since the opposite layer loses at least $E\ge q$.

Any ordinary red site avoiding $x$ and containing $y$ would
forbid the extensions of $x$ with any three of the four
remaining points of $W$, losing eight sites. This is impossible,
and likewise with colors exchanged. On the fourth layer any
red $ab+J$ avoiding $x$ would forbid at least five ordinary
sites through $x$ avoiding $y$, by taking four points of
$W-J$. None can be blue. This also contradicts $L\le4$,
and again the argument is symmetric.

We can recover the star containments on the extension layers
before any ordinary shift. If the transposition involves $x$
and another point $z$, consider the red extension singleton
traces consisting of the extension point and three ordinary
points outside $\{x,z,y\}$. Except for at most two per layer
all occur, since their sites through $x$ are private to that
star. Their disjointness graph is connected by the rank-three
fact on seven or eight points. If $z\ne y$, any further red
singleton trace using $y$ has a neighbor among these traces
on the opposite layer. There are at least ten triples there
avoiding its other two ordinary points before the two possible
deletions. Hence all such red choices agree in the predecessor,
and red extensions still lie in a star. If the swap avoids
$x$ this is automatic. The same argument applies to blue.
The predecessor centers must be distinct, since one common
star would give coverage at most $252+2\cdot84=420$.

Induct back to the original pair and apply the star estimates.
As $E\le2$, one color has at most one ordinary exception to
its star. Together with its center that exceptional site
gives a support of size at most six, proving the theorem.

## Replay

Run the [finite checks](pair_near.cpp) in this directory with
GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native pair_near.cpp -o /tmp/pair_near
leancap-run /tmp/pair_near
```

The replay returned

```text
exclusions 24, nodes 420
rank 2, deletion pairs 1863225
rank 3, deletion pairs 354025
```
