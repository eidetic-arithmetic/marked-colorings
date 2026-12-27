# Four weighted columns at the sign changes alone

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair ten points $U$ and give the 32 full choices of one point per
pair signs opposite at antipodes. At each edge of this five-cube
whose endpoints differ in sign, record the trace $T$ of the four
common choices. Let $X$ consist of four other points with nonnegative
integer weights $w$ bounded coordinatewise by a permutation of
$(2,1,1,1)$. Put $h=w(X)$.

Keep all five-sets contained in $T\cup X$ for any of the recorded
traces. **They require at least $h+4$ intersecting families** for
demand $1+w(S\cap X)$. This lower bound is sharp over the
signings. For a sign determined by one direction, all required
sites use the other eight points and $X$. Apply the ordinary
Kneser upper bound on these twelve points and add weight stars.

The [one-matching argument](four-matching.md#theorem) allows
arbitrary weights when there are additional witnesses at the
omitted pairs. The present theorem needs only the sites specified
above. In particular a site using both members of any matched
pair is never required.

## Finite proof

Adding stars at the four points reduces the question to weights
$(2,1,1,1)$ and eight names. Run the [checker](lower16_split.py)
with python-sat 1.9.dev27.

~~~bash
leancap-run python3 -B lower16_split.py
~~~

Encode choices by $x=0,\ldots,31$ with the five binary digits
specifying the ends. A sign word on the first sixteen choices
determines the rest since $31-x$ has the opposite sign. For each
word still uncovered, test that word and mark off all its images
under coordinate permutations and independent end swaps. This gives
83 tests. The 14-bit site masks use successive pairs of bits
$0$ through $9$ for $U$ and the last four for $X$. For each split
edge the checker takes all nonempty subsets of the four common
choices, adjoining all ways to complete them to size five using $X$.

Give each site eight variables for membership in the eight families.
At demand $d$ require a hit on every $(9-d)$-subset of names.
For each disjoint pair of sites forbid every common name.
At two disjoint sites of largest total demand trim to demand and
permute the names so the two palettes have the first and second
consecutive intervals of the required lengths. These unit clauses
replace the demand clauses there. No other labels are prescribed.

The 83 systems have 12,742,038 clauses in total. Glucose 4 gives
contradictions. For each proof a separate MiniSat 2.2 instance
starts with the same clauses and checks each addition by unit
propagation under its negation. Retain all additions, ignoring
deletions, until contradiction. This takes 89,850 checked additions
in the indicated replay.

## Application to two empty cores

Use the notation of [the singleton count](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
at a deficient four-set $X$ of sixteen points, with $m=3$, $z=2$.
The hypothesis on the weights of $X$ holds in every
[minimum-mass first failure](Lower-Cores.md#two-deleted-marks).
There cannot be ten points $U\subset Y$ with $a_y=1$ on $U$,
$a_y=0$ outside $U$, and a pairing of $U$ such that each core in
$M$ either contains a pair of the matching or contains both points
of $Y\setminus U$.

Indeed each full choice of five endpoints sees no whole core of
$M$. Its singleton families can supply just its weight. It needs
one of the two empty-core colors, and the opposite full choice
needs the other. Consequently all singleton families at every
point of the choice are required. Use the two colors as signs.

Let $T$ be a split trace and $T'$ the opposite trace. Both empty-core
colors are unavailable on sites in $T\cup X$, by the two choices
at the opposite edge. Each singleton family at $u\in U$ can serve
such a site only if it contains $u$. Otherwise take a full choice
through $u$ disjoint from the site. For $v\in Y\setminus U$ use
$T'+v$. It contains no whole core of $M$ by the pairing assumption.
It cannot use either empty-core color, by the two ends of the
edge at $T$. Its singleton supply equals demand, so all the
families centered at $v$ must serve there. Thus none of them can
serve in $T\cup X$.

This leaves only the three families giving $M$ and the $e(X)$
families absent from $Y$ to supply $1+e(S\cap X)$ on every
required site. The theorem forbids this.

## Consequences for the support

Still take $m=3$ and $z=2$. We have $\sum_Y a_y=10$ and
$a_y\le2$. Write $P=\{y:a_y>0\}$. Each point of $P$ is covered
by at least one of the three cores.

**All $a_y$ are nonnegative.** For each $v\in Y$ put the other
eleven points on a cycle, making every surviving core unstable.
Indeed $D\ge7$ allows at most one pair core. Put that edge in
first if present, then use the [cycle lemma](five.md#a-general-cycle-lemma)
for the others, each of size at least three. The eleven sets of
five alternate points, one per starting point, are stable. In
cyclic order consecutive ones are disjoint, so each empty-core
family covers at most five. Each point occurs five times.
The two families must therefore supply at least
$5(10-a_v)-44$ incidences with capacity ten. Thus $a_v\ge0$.

**The case $|P|=10$ is impossible.** All ten entries would be
one and the other two zero. Any two traces of cores on $P$ cover
at least five points since the third trace has size at most five.
By Hall's theorem choose disjoint pairs in all traces on $P$ of
size at least two, then complete to a matching. In the absence of
a pair core crossing from $P$ to its
complement, every core meeting $P$ in at most one point uses both
outside points. The matching above therefore meets
the hypotheses of the application. In particular this rules out
all disjoint profiles $235,244,334$ with $z=2$.

If a pair core is $\{u,v\}$ with $u\in P$, $v\notin P$, the other
two cores together cover $P-u$, of size nine. Choose four points
of each inside $P-u$ with the selections disjoint. This is possible
since each contributes at least four there. Use two matched pairs in
each selection, then pair the remaining point with $u$. Each full
choice still requires one of the two empty-core names. The only
difficulty in the application is forcing the singleton families
at $v$ on a site disjoint from $T$ when $u\in T'$.

In this case write $i,j$ for the two ends at the omitted direction.
The five-set $T+u$ and its complement in $P$ both avoid all cores.
Indeed $T$ splits at least one of the two matched pairs inside each
of the other two cores. Thus $T+u$ also has a sign. Choose
$k\in\{i,j\}$ for which $T+k$ has the opposite sign. Now set
$D=P\setminus(T\cup\{u,k\})$. The site $D+v$ avoids all cores and
is disjoint from both $T+u,T+k$. Consequently it needs every
singleton family centered at $v$, as required.

We have proved $|P|\le9$ for $m=3,z=2$, so some point has
$a_y=2$. By [the submodular bound](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
two such points must themselves be a pair core. Three would use
all three cores on a triangle, which cannot meet the vertex-cover
bound. Thus $|P|$ is eight or nine. In either case the positive
entries sum to ten and the rest are zero.

## One double entry

Suppose $P=\{p\}\cup A$ where $a_p=2$ and the eight points of
$A$ have entry one. If the points of $A$ can be paired so that
each core uses either a matched pair or two points outside $A$,
there is a contradiction, valid for arbitrary weights on $X$.

For every full choice $B$ on these four pairs, $p+B$ requires
both empty-core colors and all its singleton families. For each
$v\in Y\setminus P$, $v+B$ cannot use either empty-core color
because $p+(A\setminus B)$ requires both. Thus all singleton
families centered at $v$ are compulsory there as well. Pair $X$
arbitrarily. As in the [three-core matching](Lower-Single-Empty.md#three-larger-cores-give-a-matching),
on a retained five-set the empty-core families are unavailable,
and every singleton family must use its center. The $3+e(X)$
other families must supply $1+e(S\cap X)$ on this matching,
which is impossible.

In particular **the sizes $334$ are impossible**. Indeed their
$D=7$ forces $z\le2$ and the [single empty core
theorem](Lower-Single-Empty.md#theorem) excludes $z=1$.
At $z=2$ the entries $a_y$ count the cores through $y$, since
their sum equals the sum ten of the sizes. The preceding results
leave just one overlap point $p$ in two cores. Their traces and
the third core on $A$ are disjoint with at least two points each.
Choose a pair in each and complete the matching.
