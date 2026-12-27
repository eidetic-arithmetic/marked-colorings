# Keeping both sides of a rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A first failure with five unit marks is impossible at orders 25 and 26.
More precisely, assume the weighted price on smaller admissible grounds
with the same five unit marks. A saving at either order is impossible.
Together with the [larger-order result](rainbow-greedy.md#result), this
bounds the least order of a five-unit saving by 24.

## Proof

Use the [rainbow pair](five-squares.md#theorem) and the
[ordering of witnesses](rainbow-exceptions.md#the-two-four-sets).
We have sides $X,B$ of size four, marks $T$ of size five and $p=n-13$
outside points. Write $P$ for the common nine names. On sites avoiding
one entire side, every other name requires its own outside vertex $v$
and another point in its witness $E_v$. Each witness meets both sides
and uses only earlier outside points.

Take the last remaining outside point and remove it with its remaining
predecessors, repeating to exhaustion. The selected set $I$ is independent,
of size $r$ between $\lceil p/4\rceil$ and four by
[ordinary completion](rainbow-exceptions.md#independent-points-and-the-equality-case).
By the same completion inequality, match $I$ injectively into each side
along the witnesses. Count as extras all witness contacts with $X,B,T$
other than the two matched ones per vertex. Their total is at most
$3r-(p-r)=4r-p$, since every unselected point was removed as a predecessor.

For three selected points $D$, retain **both** collections of five-sets
in $X\cup T\cup D$ and $B\cup T\cup D$ with at most three marks and
containing no pair $v,u$ with $v\in D$, $u\in E_v$. These all use $P$.
In particular their disjointness constraints across the collections hold
in the same nine names. Other selected vertices are simply absent.

## Finite lemma

Three matched points with at most two extras cannot supply these sites.
For four matched points with one extra each, some triple cannot supply
them unless all four extras are the same mark.

Run `python -B rainbow_joint25.py 4` with python-sat 1.9.dev27 (the
argument is the worker count). [Checker](rainbow_joint25.py).
Here are details of the finite reduction.

* Label the matched slots on the two sides $0,1,2$ and $4,5,6$,
  the unused slots $3,7$, and the marks $8,\ldots,12$.
  Outside vertex $i$ occupies bit $13+i$. An extra $(i,j)$ forbids
  sites containing that vertex and slot $j$. Pad to two extras when
  necessary, which only discards constraints. Permute the three vertices
  with their slots, exchange sides and permute marks. This gives 26 rows.
* For four single extras, first normalize the first three in exactly
  this way, then try all eleven choices at the fourth vertex. For each
  possible omission swap its index with index three on both sides,
  drop its edge and normalize the remaining triple. The checker greedily
  chooses representatives meeting these lists and explicitly checks
  coverage. Twenty-one contradictory rows suffice. The only uncovered
  list consists solely of the triple with all extras at one common mark.
  If every omission gives such a triple, all four marks coincide.
* For each row choose two outside points meeting in total at most two
  marked slots, possible by averaging. Use them with three available
  marks and use the remaining marks one each with the two full sides.
  These three disjoint sites have demands four, two and two. After
  trimming, permute names so the sides use 1–2 and 3–4 and the third
  site uses 5–8. For any other site of demand $d$, require every
  $(10-d)$-subset of names to contain a chosen one. Forbid each name
  on each pair of disjoint sites. These are precisely the clauses.
* Glucose generates a contradiction. A separate MiniSat instance
  initialized with the original clauses checks each addition by unit
  propagation under its negation, retaining all earlier additions and
  ignoring deletions. The check stops only on contradiction. All 47
  rows passed. This finite lemma uses no assumption on how names in
  $P$ split between the marked and ordinary palettes.

## Conclusion

At $r=3$ there are no extras. At $r=4$ there are at most four,
and the cheapest three have total at most two unless all four costs
are one. Apply the finite lemma. In the common-mark exception omit
that mark $i$, reserve $B+i$, and pair the four outside points to
their matched slots in $X$, pairing the remaining four marks arbitrarily.
Every transversal five-set on these twelve points uses only $P$ and
avoids the two names on $B+i$. Seven names contradict the
[matching price](matching-cube.md#theorem) of eight.

This proof concerns five unit marks. The extra name and demand at a
double change the finite lemma. The induction interval for the full
problem does not shrink from this theorem alone.

## Erased centers on 21 ordinary points

In a minimum-mass first failure retain five unit marks $T$. Suppose
at least 21 points were originally ordinary. Erase the remaining
weights and as many names as units erased. Suppose the resulting
intersecting families meet the demands except possibly at sites
with exactly four retained marks. Require that on sites with at
most three retained marks every newly added membership has exactly
three, and that for each erased point $y$ there is a fixed mark
$a_y\in T$ with the following property. For each added membership
in a surviving color, **every original member of that color disjoint
from the added site contains some erased point $y$ whose $a_y$ is
in the added site**. Then this erasure is impossible.

Indeed use the [original-index ordering](rainbow-erasure.md#ordering-only-original-ordinary-points)
on $R_0$, the originally ordinary outside points. At 14 or more
such points that proof already gives the contradiction (it only
uses the original memberships through two marks). Otherwise there
are exactly thirteen, and every point of both sides was originally
ordinary. All erased points are therefore outside the sides.
For each chosen original witness replace every erased point $y$
in it by $a_y$, allowing coincidences. No contact with the sides
or with $R_0$ changes. On a tested site inside one side together
with $T$ and selected points of $R_0$, an indexed name still
requires its index by the opposite side in the repaired coloring.
It also requires a contact with the modified witness. For an old
membership this follows because the tested site has no erased
points. For a new one it follows either by the same intersection
or by hypothesis. Thus the joint proof applies with at most three
extras. The ordinary completion argument still holds since the
three common outside names occur on both sides in the repaired
coloring and the other six occur at $T$.

In particular, at **27 with six units**, no class at a mark $y$
can have all its exceptions either at exactly four retained marks
or in one list $Q+v$ with $Q$ consisting of three retained marks
and one ordinary point and $v$ ordinary. Apply the
[ordered repair](rainbow-erasure.md#a-class-at-the-sixth-mark).
Every added membership is supplied by a color originally serving
$Q+y$, so every disjoint original member contains $y$. Use any
$a_y\in Q\cap T$. This excludes $M_{43}$ and gives the
[four-exception consequence at a split](rainbow-erasure.md#a-split-exception)
also at 27 with six units. It says nothing about $M_{40}$, whose
repair can change ordinary sites.

## Four ordinary leaves at 27

With six unit marks at order 27 a marked center cannot have all
exceptions through a fixed ordinary four-set $Q$. Thus $M_{40}$
is excluded too.

Use [erasure of the sixth mark](rainbow-columns.md#erasing-the-sixth-mark)
and [the mixed ordering](rainbow-columns.md#ordering-after-the-transfers)
there, through the choice of the witnesses. These steps use no lower
bound of fourteen on $|R_0|$. The short sites are $Q+i$ for $i$ in a
set $H$ of at least two retained marks, sharing the name $c$ on $Q+y$.
Here $y$ is the erased point. Only sites containing $Q$ can have
new memberships.

Suppose $y$ is outside both sides. On sites in a test avoiding
$B$ or $X$, each indexed name still needs its index and a witness
contact. Indeed for $v\in Q$ we chose the repaired family. For
$v\in R_0\setminus Q$ a newly added membership would use $Q$ and
the name would serve $Q+i$ for every $i\in H$. If the site avoids
$B$, this contradicts $B+v$, and likewise for $X$. The index $y$
itself is unavailable since the sites omit $y$ and avoid one side.

No short site survives the forbidden pairs in a test. Indeed if
$Q+i$ misses $B$, the ordinary site $Q+y$ misses $B\cup T$.
Its name is indexed and occurs on the short site too. Whether its
index is $y$ or lies in $Q$, this excludes the site by the preceding
paragraph. Interchange sides for the other case. This includes the
columns $X+i,B+i$ since they avoid all forbidden pairs. Ordinary completion
works separately on each side, and the joint test at thirteen
originally ordinary outside points gives the contradiction.

If $y$ is on a side then $|R_0|=14$. Unless a side equals $Q$, use
[the undamaged-side argument](rainbow-columns.md#the-damaged-four-set-and-the-two-sides)
on fourteen points. Otherwise say $X=Q$. Here all indexed
families for $R_0$ are chosen original. On $B\cup R_0\cup T$
nothing is added, and on $X\cup R_0\cup T$ the only sites
containing $Q$ are $X+i$ or $X+v$. Discard every $X+i$.
The name on $X+v$ is necessarily $c_v$ and its membership is
original by the mixed ordering. Ordinary completion is intact,
so the reverse selection gives four points with at most two extras.

Run `python -B rainbow_damage.py` with the same dependency.
[The checker](rainbow_damage.py) keeps only sites with at most
two marks, discards every $X+i$, and uses all four matched points.
Pad to two extras. Permute the four matched indices and five marks
without exchanging sides. All 26 representatives give contradictions
by the same propagation check. The fixed sites are $B+i$, a triple
of outside points with two marks, and a site with two marks avoiding
the first two sites. The generator finds them in the tested set in
every case. Their demands are two, three and three. Thus the result
does not depend on how many of the five columns at $X$ are short.

## Order 24 with five units

The same first-failure exclusion holds at 24. There are eleven
outside vertices. For $r=3$ at most one extra occurs. For $r=4$ the
total is at most five. Only two sorted cost patterns with cheapest
three summing to more than two are possible:
$(0,1,2,2)$ and $(1,1,1,2)$.

Run `python -B rainbow_joint24.py 4` after the 25 checker.
[The additional replay](rainbow_joint24.py) uses the same encoding
on the 123 triples with three extras distributed over at least
two vertices, except the one common-mark orbit. All give
contradictions. In the exceptional case the fourth vertex has two
extras. Up to permuting the first three matched vertices,
interchanging sides and permuting the four other marks these are:

* Two side contacts on the same side, or on opposite sides at equal
  or distinct indices.
* A side contact and the common mark or another mark.
* Two marks including or excluding the common mark.

For these seven rows keep all four vertices with both sides but only
sites with at most two marks. Reserve the full first side with the
common mark, the second with another mark, and the first three
outside vertices with two further marks. Their demands are two,
two and three. All seven contradictions passed propagation replay.
This also avoids using any four-mark sites. The two-extras lemma
and these 130 checks together suffice through order 26.

At 23 the same proof still excludes $r=3$. With four chosen vertices
the new distributions $(0,2,2,2)$ and $(1,1,2,2)$ need more than
three extras on every triple. A common mark on the cheapest three
can also leave three extras at the fourth. The distribution
$(0,0,3,3)$ needs the triples with all three extras at one vertex.

## All five-mark first failures at 26

With a double and four unit marks, the same argument at order 26
has $p=13$, $r=4$ and at most three extras, hence at most two
on the cheapest triple. Use ten names and give the double bit
12 an extra unit of demand. For each two-extra row either the
double is absent from its marked contacts or one of their distinct
marks is the double. These choices cover all placements since
untouched marks can be permuted. The three fixed sites have
total demand nine and we assign consecutive blocks of the
appropriate lengths. The clauses for demand $d$ now run over
all $(11-d)$-subsets of names. Run `python -B rainbow_double26.py`.
[All 36 rows](rainbow_double26.py) passed the same propagation check.

By [the five-mark weight bound](heavier-five.md#theorem), **at order
26 a minimum-mass first failure requires at least six marks**.
This last conclusion uses minimality in the original problem and
does not cover arbitrary weights in a separate five-mark problem.
