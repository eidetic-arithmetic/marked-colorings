# A shortened column and nine positive points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at $n\ge16$ with **nine positive
points**, at most **four** unit marks are centers of
Hilton–Milner classes.

Two configurations would be possible with five centers. A single
block requires the following further robustness of the four-mark
price. Two blocks use the two-column argument and the triangle
of omissions together.

## Shortening column two

Keep the [four-mark problem with both complementary pairs
omitted](missing-pair.md#theorem). Thus marked parts $12$ and
$34$ can be ignored. Also omit sites with marked part **exactly
$2$** and ordinary four-set in a family $\mathcal Q$ of one
of these forms.

* All four-sets inside five specified ordinary points $H$.
* All four-sets containing three specified ordinary points $H$.

The price is still $m-4+W$ on $m\ge10$ ordinary points together
with the four marks. We prove the lower bound. In either case
$\mathcal Q$ is intersecting. For distinct $Y,Y'\in\mathcal Q$,
$$
                         Y\cap Y'\subseteq H\subseteq Y\cup Y'. \tag{1}
$$

At two four-sets with equal ordinary list of size $p=m-8$,
compare columns $1,3,4$ just as in the
[four-entry proof](missing-pair.md#four-entries-distinguish-the-two-triples).
At least one of the four-sets has column two intact, so the
three compared columns cannot agree across the two sides.
In the test of equal tuples at two triples there are two
indices $i$ with $|U_i|\le w_i$. At least one of these indices
has a full column everywhere, excluding a four-set opposite
a triple with common list of size $p+1$. On two four-sets the
side with all columns intact forces $d$ in both small columns.
The other side also requires $d$ in at least one of these
columns, impossible. All other steps through the
[tie calculation](missing-pair.md#passing-to-the-boundary)
use just columns $1,3,4$.

### Replacement in three columns

In [replacement at two pairs](four-palettes.md#local-replacement-at-two-pairs)
with equal ordinary list of size $p+2$, use the three compared
columns. At an introduction of $\alpha$ on two four-sets, on
each side some name of the two available repeats in these three
columns, forcing the other name throughout the opposite three
columns. The three entries on either side are now fixed when
one side stays fixed. At sizes four and three there is just
one available name and it occurs throughout the three columns.

Use these names for the replacement. Occurrence in three
columns suffices for each added name to avoid opposite names
at the comparisons of two four-sets or a four-set and a triple.
For the size-six tests use the split $13,24$ of the marks at
two triples, and $1,234$ for a four-set and a pair. Each
marked part misses at least one of the three columns. Thus
the [comparison of boundaries](four-palettes.md#comparing-the-boundaries)
is unchanged. In the distinguished-list argument at a pair
opposite a singleton use column three to find a column besides
the first meeting the list. This gives the ordinary palette
bounds and the usual [matrix of errors](four-cores.md#two-kinds-of-boundary-at-size-two).

### A cut before the final comparison

Use the [orders for the four entries](missing-pair.md#the-last-order).
As in [the triangle of omissions](triangle-omissions.md#the-boundary-comparison),
choose a nonzero $t_{ub}=t_{bu}$ with $u,b$ on the same side
of the cut at $H$. Use the witness pairs $E,J$ through $u,b$
respectively, each avoiding the other point. Consider
[a triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
in the calculation of the cell at $E$ opposite $b$.

In the notation there $X\supset A\supset E$ is fixed, and
the two distinct varying four-sets $Y,Y'$ both contain $b$.
They cannot both be in $\mathcal Q$. Indeed (1) would give
$b\in H$ and $u\notin H$. Thus in proving (3) we can take
the varying four-set with **all columns** present. If $c$
belonged to $V_1(X)$, the other three columns there on the
varying side would contain $a$ just as in the original proof.
All pairs of $A$ then have the four lists $K_i$ containing $D$.

Prescribe the path of [the triangle and further pair](four-marks.md#a-triangle-and-a-further-pair).
It starts with $b,u$ and has four or five points. We can make
every member of $\mathcal Q$ unstable.

* For $|H|=3$ put an edge inside $H$. If the path has no such
  edge then $b,u$ are both outside $H$. At most one point of
  $H$ is internal on the path, and at least one is outside it,
  since the last three positions cannot contain three
  nonconsecutive points. Add the edge using these free ends.
* For $|H|=5$ use two disjoint edges inside $H$. If $b,u$
  are in $H$, use their edge. Among the three remaining points
  of $H$, use an existing edge if possible. Otherwise at most
  one is internal since the remaining internal positions are
  consecutive, and at least one is outside the path. If $b,u$
  are outside $H$, at least two points of $H$ are outside the
  path. With an existing edge in $H$ pair two outside points.
  Without one, at most two points of $H$ are on the path,
  at most one internal. Thus two edges can be added, using
  a path endpoint with an outside point if necessary.

Complete the forest with $1,2$ consecutive and $3,4$ consecutive.
This kills all omissions and proves (3) by the original
Schrijver argument. For (5), even when column two is absent
at $Y_0$, the two columns three and four contain $d$, excluding
it from all columns present at $X_0$. Only columns one and
three at $X_0$ are needed. All comparisons of the smaller
intersection $M_{13}\cap M_{14}$ now hold as in the
[four-entry proof](missing-pair.md#the-last-order), and the
[removal of signs](four-marks.md#removing-the-signs-from-two-triples)
can use column three to find a missing name. This fills the
chosen cell and completes the proof.

## Five centers

Take any five such unit centers and one maximal Hilton–Milner
class at each. Their [six-point blocks](thin-three.md#six-point-blocks-of-unit-centers)
consist entirely of positive points. If two blocks differ they
omit one another's centers, by exchange since the two exceptions
meet on nine points. Each group sharing a block has at least
two centers. Erase the five classes and their five units.
Four marks of total weight $w$ remain, with $n-9+w$ names.

If all five have the same block, its sixth point can be called
$2$. The only possible losses have marked part $2$ with four
of the five erased centers. The shortened column theorem is
a contradiction.

### A pair and a triple

Otherwise there is a pair of centers $a,b$ and a triple of
centers $H$. Write $T=\{1,2,3,4\}$ for the four remaining
marks. The two blocks must be
$$
                     T+a+b,\qquad H\cup\{1,2,3\}
$$
after relabeling. The only possible losses are at $T+a,T+b$
and the three sites on $1,2,3$ and a pair in $H$. As in
[the triangle of omissions](triangle-omissions.md#seven-positive-points)
there is a spare name at every site on $4$ and four now ordinary
points meeting $H$ just once. Indeed all three classes of $H$
miss the site, while the classes of $a,b$ can serve only
through their own centers on such a site.

We show that the two losses at $T+a,T+b$ are harmless.
Let $V$ consist of the $N=n-6$ points outside $T+a+b$,
including $H$. The original palettes at $T+a,T+b$ were
identical and tight by [repair](repair.md#one-exception).
They had $w+2$ names. Both classes at $a,b$ served both sites,
and none of the classes at $H$ did. Thus the remaining palettes
still agree and have $w$ names.

Take the system on $V+a+b$ consisting of the five-sets of $V$
and all four-sets of $V$ extended by just $a$ or just $b$.
The latter sites each have at least two names. The classes
at $a,b$ missed them, and the three classes at $H$ can only
have served through their centers. The system avoids the
common palette at $T+a,T+b$, leaving at most $n-9=N-3$ names.
After deletion of any $v\in V$ it avoids the $w+1$ names at
$T+v$, leaving at most $N-4$ names.

By [the two-column lemma](two-hm.md#two-columns-with-a-name-lost-at-each-point),
if all $N-3$ occur, one is absent on the five-sets of $V$.
Avoid that one also on both columns, using the second choices.
Thus the chosen ordinary names on this system number at most
$N-4$. Choose freely on sites containing both $a,b$.
Every singleton deletion now leaves at most $N-4=p+2$ chosen
ordinary names, where $m=n-4$ and $p=m-8$.

This supplies everything needed from the sites $T+a,T+b$ in
[the boundary comparison](triangle-omissions.md#the-boundary-comparison).
In the cycle argument, count these sites as having no name in
$D$. Every stable site disjoint from either is ordinary and
already has a name in $D$. Thus the same proof gives the
contradiction also for two groups.
