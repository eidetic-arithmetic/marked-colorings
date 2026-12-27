# Four consecutive multicoloring prices

Jason Gray and Nick Etz · Eidetic Arithmetic  
Investigation, finite checks and drafting assisted by OpenAI models.

## What fails at four

The eight-letter version of [Theorem AH](../../staging/marked-colorings/papers/01-companion-multicoloring-prices/three.tex)
is false, even for identical adjacent copies. Split twelve letters into
three blocks, each with a center and three leaves. For each four-set
choose any block represented at least twice. Give it the center color
of that block if its center is present and its leaf color otherwise.
Each class is intersecting. Use this coloring on both copies.

For **every** eight-set U and two colors D, take the triples A in U
for which both colors occur on four-sets in U minus A. Their
disjointness graph is bipartite.

* Two center colors force A to avoid two points. Triples on six
  points give just a matching.
* A leaf color requires two surviving leaves. If just two are in U
  this again forbids two points, and fewer make the test impossible.
  For two complete leaf triples A uses at most one from each, so
  must meet the remaining pair. Choosing a point there gives a
  two-coloring.
* For one center and a complete leaf triple, A avoids the center
  and uses at most one leaf of that triple. It therefore uses at
  least two of the other four points. Choose two, mapping to the
  disjointness matching on pairs of four points.

In an AH extraction with active complements and empty common
intersection through each selected A, both colors must occur off A.
Thus even freedom to choose D cannot repair this extraction. This
does not obstruct the price sequence.

## A common center in every rank

Let d be at least two, n at least 3d, Y connected, and write
$t=dk-d+1$, $N=nk-2d+2$. Assume the scalar price at t on
$KG(n,d)$ is N. At four and twelve use the [marked price theorem](stahl-next/distance.md#theorem).
Write F for a coloring there with N names and lists of size at least t,
and G(S) for the union on d-sets inside S.

**Visibility test.** Choose three letters Z, one of them z, and
a palette R of size 3k. Put $V=[n]\setminus Z$ and
$D=\Omega\setminus R$. Use any connected nonbipartite disjointness
graph Q on $(d-1)$-sets A of V such that
$$
 |D\cap G(V\setminus A)|\ge |D|-t+k.
$$
Require the union of $F(A+z)\cap R$ over Q to have size at most k.
Here plus a letter denotes adjoining it. Both the palette and the
witness graph can depend on F. No hypothesis on the other two columns
or on names used incidentally in V is needed.

**Transfer.** One fixed graph H has upper bounds
$nk-2r+\max(0,\chi_k(Y)-3k)$ for $0\le r<d$, and lower bounds
$nk-2r$. If equality occurs at any of these lower bounds and the
resulting center passes the test after descent, then
$\chi_k(Y)\le3k$.

Triangulate every edge of Y by one fresh vertex, retaining the edge.
This preserves feasibility on any palette of at least 3k at fold k.
Use a single center $KG(n,d)$. For every Z,z take a copy of the
categorical product of the triangulated input and $KG(V,d-1)$.
Identify its row at a fixed original root with the center entries A+z.
Join every entry indexed by A to the center d-sets in V avoiding A.
There are no further edges. This is the shared-center version of
[the two tests](tripling.md#the-two-tests).

At fold dk use n groups of k names, plus the excess names in the
upper bound. Use unions in the center. Transfer the input coloring
to the three Z groups plus the excess, permuting the root list to
the z group. Add the groups of A in each row. This checks also the
identified edges. To descend, drop two palette names. A list meeting
neither loses its least entry, a list meeting one keeps the rest,
and a list meeting both adds the least remaining palette name it
lacks. For disjoint lists the partner of a double deletion loses
the added name if it had it. Scalar optimality after descent gives
all lower bounds.

At t every selected entry needs at least k names of R by visibility.
At the root these portions coincide. If a row has constant portion P,
the other two rows on an incident triangle avoid P at every selected
entry, since every index has a neighbor. Across an edge of Q the two
portions partition the remaining 2k names. A walk of length two
therefore gives equality in the same row. Even walks connect all
indices by nonbipartiteness. Induction along the input yields the
required k-lists, disjoint across each edge by comparing neighboring
indices. The singleton input is immediate.

For four this single construction with the [three-price input](../../staging/marked-colorings/papers/01-companion-multicoloring-prices/three.tex)
$\chi_k(Y)=3k+\mathbf1_{k\notin M}$ would suffice if every center
passed. Necessity of a nonzero additive monoid follows independently
from attainment of fractional price three and addition of tight folds,
which are exactly $4M$ under the prescription.

## Three successive deletions

Suppose three letters can be removed successively, each time losing
k names from the union. Choose z last. Take R to be all lost names.
Then the root condition holds automatically. In the remaining nine
letters the test asks exactly for a nonbipartite component of triples
A with $|G(V\setminus A)|\ge6k-3$.

**Four deletions suffice without any further hypothesis.** Let U be the
remaining eight letters. Complementary four-sets partition the remaining
$8k-6$ names. Call A bad if at least $3k-2$ names occur on every
four-set in U through A. Otherwise at least $5k-3$ names occur off A
in U by complementarity. For such A the fourth deleted letter w
forces all k names lost at its deletion onto A+w, by exclusion.
For any two disjoint good A,B, B+w thus supplies the additional k
names off A in V.

Four consecutive sliding triples on six distinct letters cannot all
be bad. Choose $3k-2$ common names at each. Consecutive choices lie
in one t-list, losing at most $k-1$ per step. The end choices intersect,
impossible since the end triples extend to complementary four-sets.
The [window check](four_windows.py) shows that two intersecting
families of triples cannot jointly hit all 10,080 distinct window
systems. It uses two variables per triple, forbids each disjoint pair
in either family and requires a hit in each system. Thus good triples
contain an odd cycle, as needed. Four letters with k names each
supported through that letter suffice for these deletions by scalar
optimality on the smaller grounds.

**Three deletions suffice if each remaining letter has at least k−1
distinct names charged to it**, with charges disjoint and supported
only on sets through that letter. Reserve k−1 per letter. Three
residual names remain and each four-set uses at least one. If a
triple fails visibility, some residual name is absent off it or a
reserved name at some j outside it is absent there. In the latter
case every four-set off the triple containing j uses at least two
residual names.

The [nine-letter check](four_nine.py) refutes a bipartition of the
visible triples. Its triple labels are the three missing residual
names, two independent parts, or a missing reserve at j. Its four-set
bits record actual residual incidences. The three pair clauses for a
missing reserve require at least two bits. One may put the first
triple in the first part by symmetry, moving just one triple there
if both parts were empty. Independently permute residual names on
the first four-set to include name zero. The formula is unsatisfiable.
Both checks use Python with python-sat and CaDiCaL 1.9.5.

## Why the counterexample passes

In the block example delete the three centers, leaving only the
three leaf colors. Every triple taking one leaf per block is visible,
since the other two leaves in any block can be combined with one in
each other block. The transversal triples contain a triangle. Thus the
nine-letter test works precisely where eight-letter visibility failed.

In fact partition 3d letters into d−1 blocks each with three leaves
and distribute three centers arbitrarily among them. Color a d-set
by choosing any repeated block, then any center in it present in the
set, or its leaf color if none is present. Adjoin k−1 full stars per
letter. Use the centers for Z and their colors and stars for R.
Take three disjoint leaf transversals as Q. In V minus any transversal
each leaf color occurs by doubling its block, and all remaining
leaf stars occur. That gives $(d-1)(2k-1)$ names, exactly the
threshold. A+z has its unique repeated block at z, so the pin holds.

## One residual mark

After three deletions recharge every name supported through a single
point of V to one such point, making all choices once. A charge of k
gives the fourth deletion. Otherwise write the counts as $k-1-e_i$,
with $e_i\ge0$. There are $3+\sum e_i$ residual names, none with a
common point. At a four-set E at least $1+e(E)$ residual names occur,
where e on a set means the sum there.

The [one-mark check](four_mark.py) also gives visibility when the total
is one. Here are details of the encoding. In the six letters S off A,
there are $6(k-1)-e(S)$ reserves and four possible residual names.
Failure requires at least $1+e(A)$ omissions among these combined
possibilities. Record just that many, allowing a count at each
reserve point j. On every E in S, the residual list must avoid the
omitted residual names and pay, in addition to $1+e(E)$, the sum of
the recorded reserve omissions in E. The code uses unary counts with
prefix clauses. Negative unary bits on the left of the cardinality
constraint implement this extra demand. Either independent-part bit
can waive the omission requirement. The residual names may be ordered
by first appearance, allowing ties. The solver returned UNSAT
(147,180 conflicts). Run all three scripts without arguments.

## A uniform finite bound for visibility

**If the visibility test fails on any twelve-letter center with
lists of size at least $4k-3$, it fails for some $k\le35$.**
This is a finite reduction for the sufficient test only.

Charge every name having a common point to one such point.
Write $s_i=k-h_i$ for the charges at i and m for the uncharged
count. By deletion $h_i\ge0$ and $\sum h_i=m+6$.
A nonstar has at most 131 sites by Hilton–Milner
($\binom{11}3-\binom73+1$). Thus the total number of omitted
incidences of charged names on their stars is at most
$$
165(12k-6-m)+131m-495(4k-3)=495-34m.
$$
In particular $m\le14$. Write $j=m-h_i$. On the other eleven
letters the uncharged names have at least $L(j)$ incidences, where
$L(j)=\binom{6+j}4$ for $j\le5$. Indeed they pay at least
$(h(E)-3)_+$ on each E. At fixed sum $6+j$ this sum of positive
parts is minimized by balancing the eleven weights: moving one
unit from a heavier point to a lighter one when they differ by
two or more cannot increase it, by pairing sets exchanged by
their transposition. The balanced weights are zeros and ones.
Consequently for $j\le5$ the total omissions of names charged at i
are at most
$$
165s_i+45\sum_{a\ne i}s_a+131m-L(j)-165(4k-3)
=225-120h_i+86m-L(j).
$$

Call a charged name safe if it occurs on every six-ground containing
its point, meaning on at least one four-set therein. An unsafe name
costs at least ten omissions. If a point has no safe name, then for
$j\le5$
$$
10k\le225-24h_i+86j-L(j)\le359,
$$
by checking $-6\le j\le5$ (the maximum is at 4).
For $j>5$ the global bound gives $10k\le495-34j-24h_i\le291$.

Thus for $k\ge36$ remove one safe name per letter. Lists lose at
most four entries, so the result is a valid center for k−1 with
possibly oversized lists. Lift any successful test by restoring the
three removed Z names to R and the others to D. Visibility increases
by six on each tested six-ground, exactly the required increment.
The pin union increases by at most one since only the name charged
to z can enter there. This proves the reduction. It does not say
that checking the **prices** through 35 suffices.

## An exact finite obstruction for each monoid, in all ranks

Here is a separate decision theorem. It tests graph existence itself.
It is expensive even for small generators. It does not settle whether
the obstruction ever occurs at four.

Let $d\ge2$, $0\ne M\subseteq\mathbb N$ an additive submonoid
containing zero, $q=\min M_{>0}$, and $g=\gcd M$. If given by generators,
use those positive generators B. For $1\le i\le q$ put
$\epsilon_i=\mathbf1_{i\notin M}$. Form one categorical product P with
factors
$$
 KG(3db,db)\quad(b\in B),\qquad
 KG(3di+\epsilon_i,di)\quad(1\le i\le q).
$$
Duplicates may be dropped. Put $v=|V(P)|$. Write $a_I$ for an
independent set's incidence vector, including the empty set. Call I
full if $3|I|=v$. Use these **two finite obstructions**.
Either prevents realization, and in their joint absence P realizes
the sequence.

1. For some positive multiple h of g outside M, P admits a coloring
   at fold $dh-d+1$ on $3dh-2d+2$ names.
2. For $0\le h<g$, put $s=d-1-\mathbf1_{h=0}$. There exist a
   multiset T of nonfull independent sets and a nonnegative integral
   vector u of length v satisfying
   $$
   \sum_{I\in T}(v-3|I|)+3\|u\|_1=sv
   $$
   and the lattice membership
   $$
   \left((dh-d+1)\mathbf1+u,\ 3(dh-d+1)+s\right)
      -\sum_{I\in T}(a_I,1)
   \in \sum_{I\ {\rm full}}\mathbb Z(a_I,1).
   $$

**Proof.** A graph satisfying the upper bounds maps to each factor
by its corresponding coloring, hence maps to P. Conversely P satisfies
every upper bound at dk by adding generator colorings in M, or using
the representative i followed by copies of q outside M. Descent gives
the upper bounds at every remaining fold. Thus failure on P rules out
every graph. Any price strictly below target descends to a strict
failure at the first fold of the same block.

The product contains a triangle and is vertex transitive. Averaging
over translated triangles gives $3|I|\le v$. Consequently the second
test has finite search space for T and u and can use Smith normal
form. The first test is finite since after dividing by g the monoid
is cofinite: take shortest sums reaching each residue modulo q/g
and add copies of q/g. Reachability follows because in a finite
cyclic group the generated monoid is the generated subgroup.

At a failure in a block k in M or outside the multiples of g, pad
to exactly one name below target. Take u to be the excess coverage
above demand and T all nonfull classes. Counting incidences gives
the stated budget. Shifting k to its residue h changes the augmented
vector by a lattice element: every generator coloring on P is
entirely full by averaging, and Bézout gives $(dg\mathbf1,3dg)$
in the lattice. This proves necessity of one of the tests for
failure, since holes within multiples of g were checked separately.

Conversely a signed lattice expression in test 2 can be made
nonnegative by adding enough copies of the sum over **all** full
classes. By transitivity this sum has the form $(b\mathbf1,3b)$
with $b>0$ since generator colorings exist. Take the number of
copies divisible by dg. This increases h by a multiple of g
and produces actual lists at arbitrarily large positive k in that
residue, with the stated excess u. Trim the lists. Large multiples
of g belong to M, and nonmultiples never do, giving strict failure.
In particular a signed obstruction proves impossibility for a whole
infinite progression. No assumption of normality of the independent
set semigroup enters.

At four the h=0 test is unnecessary. Replace each letter of twelve
by a disjoint block of size i or b in the corresponding factor to
map $KG(12,4)$ to P. Its scalar price rules out any such saving.
The remaining questions are whether a finite hole can be filled by
the product and whether a nonzero residue can spend just $3v$ in
the second test. A counterexample to the visibility test alone
would answer neither.

## A single bounded obstruction with no signed variables

One can go further. Write B for the distinct exact factor indices
(including q), $b_*=\max B$, and $C=(d-1)v/3$.
Call a coloring reduced if in **each** exact factor at least one
point has no entire coordinate star among its color classes.
Unused colors count as empty classes. Define
$$
 K=\left\lfloor\frac{3db_* C+C+2d-1}{3d}\right\rfloor .
$$

**Criterion.** The sequence is realizable if and only if for no
$1\le k\le K$ does P have a reduced coloring at fold $dk-d+1$ with
$$
 3dk-2d+1+\mathbf1_{k\notin M}
$$
names. At rank four one need only check gaps of M, using $12k-6$
names, and may replace K by $\lfloor b_*v+v/12+1/2\rfloor$.
In all ranks the test can be made with lists of exactly the stated
fold. A witness is a finite impossibility certificate. In the
absence of a witness the same P works for every block and residue.

### The full classes

We give the needed equality argument to account also for the
factors with one extra letter. On $KG(a,p)$ let the walk choose
a uniform disjoint neighbor. The span of containment indicators
of j-sets contains the preceding span, by summing over extensions.
On the indicator for J the walk gives
$$
 \frac{\binom{a-p-j}{p-j}}{\binom{a-p}{p}}\,
 \mathbf1_{J\cap X=\varnothing}.
$$
By inclusion-exclusion this acts on the jth successive orthogonal
difference as the scalar $(-1)^j(p)_j/(a-p)_j$ with falling
factorials. Indeed the spans are invariant and the walk symmetric.
The last span is everything. Here $a\ge3p$, so the only nonconstant
eigenvalue of magnitude at least one half is $-1/2$ at j=1 in
exact factors. The product walk is the tensor product, so its
bottom space consists of sums of these single-coordinate functions.

For the indicator f of a full class, the walk inner product with f
is zero by independence. The constant part contributes $1/9$ and
the centered squared norm is $2/9$. Equality at the bottom forces
f to be a constant plus such a sum. Two nonconstant coordinates
would give at least three values by taking independent minima and
maxima. In the one remaining coordinate f has the form constant
plus the sum of point coefficients on X. Swapping two points
shows all distinct coefficients differ by one in absolute value.
If both levels occurred twice, choosing two points in all three
possible proportions with a common remainder would give three
values. Thus one level is a singleton. Density one third chooses
the star, not its complement. This proves that **all full classes
are entire stars in exact coordinates**.

### Removing common layers

Take a failure at the first fold of a block with the displayed
number of names and exact lists, by padding and trimming. If every
point of an exact factor b has a full star, remove one copy at
each point. Each list loses db and the palette loses 3db.
The resulting block $k-b$ is positive since otherwise the remaining
palette size would be negative. A gap stays a gap by additivity.
Starting in M, the new palette is still strictly below target even
if the new block is a gap, in which case pad by one empty class.
Repeat to obtain a reduced failure.

Let m count nonfull classes, including empty ones. Each costs at
least three in the incidence budget since v is divisible by three,
so $m\le C$. For each exact factor b let $w_{bi}$ be the number
of copies of the star at point i and let $L_b$ be the range
(maximum minus minimum) of their sum on a db-set. The minimum
point weight is zero by reduction. Exchanging a heaviest and a
zero point gives $\max_i w_{bi}\le L_b$. Because the coordinates
vary independently, the total full contribution has range
$\sum L_b$. Exact list size makes this the range of the contribution
of the m other classes, at most m. Consequently
$$
 3dk-2d+1+\mathbf1_{k\notin M}
 = m+\sum_{b,i}w_{bi}
 \le m+3db_*\sum_b L_b\le (1+3db_*)C.
$$
This proves the bound and the claimed equivalence. At four use
the diagonal lower bound and the extra unit in a gap.

The dependence on v is large. The useful structural conclusion is
that only the nonfull classes and the point-weight variation they
pay for can obstruct the construction. Identical layers of stars
carry precisely the additive operations already allowed by M.

## The first gap never obstructs

When $1\notin M$, the same product satisfies $\chi_1(P)=d+3$.
In particular **at four both $\mathbb N$ and
$\mathbb N\setminus\{1\}$ are realized**, and for all other monoids
only gaps $k\ge2$ need testing. The analogous two conclusions hold
in any rank with the diagonal scalar formula.

In each factor $KG(a,p)$ we have $a\ge2p+d+1$. Place $2p+d+1$
points on the sphere $S^{d+1}$ by normalizing
$(-1)^i(1,i,\ldots,i^{d+1})$ at consecutive integer indices i.
Every open hemisphere contains at least p points. For a normal
having no zero readings, the polynomial before alternating signs
has at most d+1 sign changes. Within each constant-sign run at
least half the length rounded down is positive after alternation.
This gives at least $\lceil(2p+d+1-(d+2))/2\rceil=p$.
For zero readings perturb to make all of them negative, possible
by Vandermonde independence of the at most d+1 affected vectors,
preserving all other signs.

For every normal choose in each factor any p points strictly on
the positive side. The resulting product vertices at antipodal
normals are adjacent for every pair of choices. Thus each color
gives an open set of normals where some such choice has that
color, and this open cover has no antipodal pair in one member.
The Borsuk–Ulam theorem requires at least d+3 members: otherwise
a subordinate partition of unity into the simplex of dimension
at most d+1 takes equal values at some antipodal pair. Descent
gives the matching upper bound and forces the entire first block.

## Status and next test

The general decision theorem is unconditional. Universal success
at four is open here. The eight-letter obstruction explains why
the literal path argument fails. The shared-center route would
settle every monoid at once if visibility holds through 35 for
oversized lists. A different route is to exclude reduced failures
on P directly. In that approach the range inequality costs only
one unit per varying class, while the full-incidence estimate
charges a class solely for its size deficit. The next question
is how much simultaneous variation a collection of almost-full
classes can cancel on all coordinate exchanges.
