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
settle every monoid at once if visibility holds at k = 14 for
oversized lists, by the three-column argument below. A different route is to exclude reduced failures
on P directly. In that approach the range inequality costs only
one unit per varying class, while the full-incidence estimate
charges a class solely for its size deficit. The next question
is how much simultaneous variation a collection of almost-full
classes can cancel on all coordinate exchanges.

## The three columns force the entire split

There is a stronger, reversible reduction. It removes the unbounded
star multiplicities and the search over candidate palettes from the
visibility problem.

Use the notation of the common-center test, permitting oversized lists.
At every selected A the three lists $F(A+z)$, $z\in Z$, each need
at least k names in R. The pinned column has a common k-set. The
other two columns avoid it by the disjoint partner rule. Along every
edge of Q their opposite entries are complementary in the remaining
2k names. Even walks therefore make each column constant. We have
a partition
$$
 R=\bigsqcup_{z\in Z}P_z,\qquad |P_z|=k.
$$
Moreover for each A there is **equality of sets**
$$
 F(A+z)=P_z\ \sqcup\ (D\setminus G(V\setminus A)).
 \tag{1}
$$
Indeed the second summand has size at most $t-k$ and the list can
use no other names. This also forces all these lists to have size t.

Charge names supported through a point to one such point, fixing
choices independently of the test. A charged name in $P_z$ must be
charged to z, since it occurs on both ends of a disjoint pair with
z appended. Conversely a name charged to z cannot lie in D: it
would be absent in $V\setminus A$ and required in every other column
by (1). Thus R contains **exactly** the charges on Z among charged
names. All charges on A occur on A+z, and all charges on
$V\setminus A$ are witnessed there, again by (1). This includes
partial stars with arbitrarily many missing incidences.

## A finite incidence problem independent of the fold

Here is an exact equivalent of universal visibility at four. Set
$h_i=k-s_i$ as before, let C be the residual names and $m=|C|$.
Write $B_E\subseteq C$ for the residual list on a four-set E.
It suffices and is necessary to consider the following abstract data.

* $0\le m\le14$, nonnegative integral $h_i$ with sum $m+6$.
* The support of each residual name is nonempty, intersecting and
  has empty total intersection.
* On every four-set E,
  $$
    0\le o_E=|B_E|-h(E)+3\le3.
  $$
  For each i in E specify $a_{Ei}\ge0$ integral with
  $\sum_{i\in E}a_{Ei}\le o_E$.

The lower inequality follows by counting charges. For the upper one,
partition the other eight points into two four-sets. Their residual
lists are disjoint from each other and from $B_E$, and together
require at least $m-h(E)$ names. Take $a_{Ei}$ to count charges
at i absent on E. The cap on m was proved above.

**Test on the data.** Choose three letters Z. For any triple A in
the remaining nine letters V put $S=V\setminus A$,
$B(S)=\bigcup_{E\subset S,\,|E|=4}B_E$. Keep A only if

1. $o_{A+z}=0$ for all three z, and for every i in S some four-set
   E in S through i has $a_{Ei}=0$.
2. With $J_A=\bigcap_{z\in Z} B_{A+z}$, the three differences
   $T_z=B_{A+z}\setminus J_A$ are pairwise disjoint of respective
   sizes $h_z$.
3. $B(S)$ contains $C\setminus(J_A\cup\bigcup_z T_z)$.

Group the retained A by the ordered triple of sets $(T_z)_{z\in Z}$
in increasing letter order. Require that some group for some Z
contain an odd cycle of disjointness.

**Equivalence.** A successful test lifts to the original lists.
Use the charges on Z and the three $T_z$ for R. The common part
has size $h(A)-3$. All charges on S are witnessed there by rule 1.
Together with rule 3 this gives at least
$$
 6k-h(S)+m-(h(A)-3)-h(Z)=6k-3
$$
names of D there. Rule 1 forces all charges present in each column,
so the pin holds by rule 2.

For the other implication start with arbitrary abstract data.
Realize them with $k'=3+\max_i h_i$ and $k'-h_i$ charges at i.
Order the charges at each point once, and on E omit precisely the
**first** $a_{Ei}$ charges at i. Add the lists $B_E$. These lists
are disjoint on disjoint sites and meet demand. They use a palette
of size $12k'-6$. The scalar theorem ensures no name is unused.
If visibility holds here, (1) gives rules 2 and 3, and forces
$o_{A+z}=0$ since all charges there are required and the list is
exact. At each i in S its first charge is witnessed in S, giving
rule 1. This nested omission construction explains why it suffices
to remember counts, even though unrelated omission patterns are
permitted in the original coloring.

In particular universal visibility is equivalent to visibility for
**one value $k=14$** with oversized lists. Indeed, among the 165
sites through i each nonstar occurs at most 130 times: it must meet
a fixed witness off i, excluding 35 triples. Summing the residual
lower demands through i gives
$$
 120h_i+45m-225\le130m,\qquad h_i\le11.
$$
Thus all abstract data can be realized directly at 14. Equivalently,
one can pad a smaller failure with full stars, using (1) to strip
them back from any putative successful test.

This reduces a sufficient route for all monoids to a single finite
assertion. A failed datum would refute universal visibility alone.

## The third deletion may leak twice

Here is a robust version that does not depend on the number of
names in the original support of the third group.

Use nine letters V, three letters Z, a chosen z in Z, and D of
size $9k-6$. Within V let D consist of $k-1$ names per letter
supported through that letter on V, and three further names. Assume

* on all four-sets in V together at most two incidences lie
  outside D, counting repetitions of the same name, and
* the portions outside D on all A+z together use at most k names.

Then the center passes. In particular one can make two exact
successive deletions followed by a third on which k designated
names have at most two occurrences left in V, provided the
remaining D has the specified reserves. Use the last deleted
letter as z. Names lost in the first two deletions cannot occur
in that row.

For the proof, pad the two losses to a multiset of size two on
four-sets of V. On a four-set E of multiplicity b the three further
names must pay at least $1-b$ incidences, or at least $2-b$ if a
reserve through a letter of E is absent. If A fails to see
$6k-3$ names of D off A, one further name is absent or a reserve
at j is absent throughout the six letters. In the latter case
the stronger demand holds simultaneously at all sites through j
there.

The [five finite checks](four_losses.py) exclude a bipartition as
in the ordinary nine-letter argument. The loss sites are classified
by intersection size 0 through 4, including a repeated site. On
four-sets the bits 3 and 4 encode multiplicities at least one and
at least two. On triples these same indices label the two parts.
The first-appearance order of the three further names is free even
after fixing the losses. The five UNSAT runs took respectively
129166, 83563, 109355, 153374 and 93637 conflicts in CaDiCaL 1.9.5.
This gives Q and the second hypothesis pins the row.

## A single test fold at every rank

Here is the general form of the incidence reduction. Let $d\ge2$
and assume the scalar prices at $t=dk-d+1$ on both $n=3d$ and
$n=3d-1$ equal $nk-2d+2$ for all k. Set
$$
 L=\binom{3d-1}{d-1},\quad
 B=\binom{3d-2}{d-2},\quad
 J=\binom{2d-1}{d-1},\quad
 M_*=\left\lfloor\frac{(d-1)L}{J-1}\right\rfloor .
$$
Then universal visibility on $3d$ letters is equivalent to visibility
at the single index
$$
 k_*=d-1+
 \left\lfloor\frac{(d-1)(L-2B)+(L-J-B)M_*}{L-B}\right\rfloor .
$$

Indeed the two scalar assumptions guarantee no unused name and
$s_i\le k$. Charge every name supported through a point to one
such point. Each remaining name has at most $L-J+1$ sites by
Hilton–Milner. Comparing total incidences with $3Lt$ gives
$m\le M_*$. The residual demand at E is $h(E)-(d-1)$ with
$\sum_i h_i=m+2(d-1)$. A nonstar has at most $L-J$ sites through i,
by a witness off i. Thus
$$
 (L-B)h_i+B(m+2(d-1))-(d-1)L\le (L-J)m .
$$
Here $L-J-B\ge0$ by Pascal's identity. This bounds every $h_i$ by
$k_*-(d-1)$. Partitioning the complement of E into two d-sets
bounds the residual list on E by $h(E)$ as before, so each
omission count is at most $d-1$.

Realize the same residual lists with ordered reserves at $k_*$,
omitting initial segments of the recorded lengths. Any successful
witness has the split (1). For each selected A it uses every
reserve on A and z in the corresponding list, and sees the first
reserve of every point of $V\setminus A$ on that ground.
Consequently the same residual split lifts to the original coloring:
use all its Z charges in R, with the three residual column portions.
There are no omissions through A or z on the column sites, and
all reserves on the test ground are seen since each point there
has a site with zero omissions. The residual lists did not change.
This proves the single-index assertion. The resulting indices for
ranks two through five are 2, 6, 14 and 32 respectively. This theorem reduces the
compatibility question separately from the scalar price problem.

## Persistence on adjacent copies

Every successful visibility test freezes all selected A+z sites for
**one step**, without a star hypothesis. Indeed in a cross-disjoint
neighbor the sites on $V\setminus A$ in the original coloring force
at least k outside names. A disjoint partner B of A, with each of the
other two outside letters appended, excludes the other two portions.
Equality (1) forces the entire list. Iterating this argument in general
would require the exclusions from $V\setminus A$ again.

For the block family that defeated eight-letter extraction, the
following larger collection persists along **arbitrary paths**.
Keep just the following sites on $3d$ letters partitioned into
three outside letters and $d-1$ leaf triples.

* A leaf transversal plus one outside letter has its outside color.
* A leaf transversal plus a second leaf of triple j has leaf color j.

Use $k-1$ further private colors per point on every retained site
through it, all distinct and different from the indicated colors.
The hypothesis is only that these lists occur at the retained sites
of the initial copy. The rest of the coloring is arbitrary.

For each retained site E and each other indicated color there is
a disjoint retained site of that color. For another outside color take
a surviving transversal and that outside letter. For a different
leaf color take both remaining leaves of its triple and one available
leaf elsewhere in each other triple. Also every point off E occurs
at a disjoint retained site: choose an outside letter off E and
a surviving transversal, including the specified point in the
appropriate role. Hence every name outside the list of E is excluded
by retained sites alone. This proves equality at all retained sites
in the next copy, and induction proves persistence. Transversals
witness the test as before. In particular, none of the colors is
required to be a global star. At four the center color of a block
can also be allowed on its three leaves with any fourth point.
These extra sites intersect the retained sites of that color.

The [incidence checker](four_incidence.py) takes one abstract datum
as JSON, checks all hypotheses, and returns a witnessed odd cycle or
null. Its search groups all triples by their three column differences.
Run it without arguments for both block priorities, the seven-cycle
example with five charged centers, and a six-nonstar example with
overlapping residual classes and omitted reserves. The last example
uses the nonempty column differences even though no residual name
is supported through a single point. These are checks of individual
data, not an enumeration of the finite problem.

## Research brainstorm, 28 December 2026

The aim is still one graph for the whole prescription. I would first
try to prove an odd-cycle theorem about **overlaps of unions**. There
is a reason to change the test. The three-column proof started with
a common palette and recovered all the lists. In the reverse direction
we can now recover the common palette from two numerical readings on
an edge. This is an equivalence, including for oversized lists. The
claim that such a cycle always exists remains open.

### A numerical edge test that remembers the names

Use [the common-center notation](#a-common-center-in-every-rank) in
any rank. Fix Z. At a $(d-1)$-set A outside Z write
$$
 X_{Ai}=F(A+i),\qquad L_A=\bigcup_{i\in Z}X_{Ai},\qquad
 H_A=G(V\setminus A),\qquad b=N-t-2k.
$$
The two unions $L_A,H_A$ are disjoint. Make a graph on these A.
For disjoint A,B keep the edge exactly when
$$
 |H_A|,|H_B|\ge b,\qquad |L_A\cap L_B|\ge3k.                 \tag{2}
$$

**Theorem.** Visibility is equivalent to an odd cycle in this graph
for some Z. In fact each connected component with an edge already
has a unique ordered partition of its shared names into three
k-sets. An odd cycle is needed in the transfer to the other rows.

**Proof.** Write $P=L_A\cap L_B$ on an edge. A name of P occurs
in just one column at each end, with the same column index, since
different indices give disjoint sites across the edge. Hence
$$
 3t\le\sum_i |X_{Ai}|
 \le 3|L_A|-2|P|
 \le 3(t+2k)-6k=3t.
$$
Equality throughout gives $|P|=3k$, $|L_A|=t+2k$, $|H_A|=b$,
and $L_A,H_A$ partition the palette. Every name outside P in
$L_A$ occurs three times. Thus the names occurring exactly once
in row A recover P **independently of B**. The three lists have
size t and their common part has size $t-k$, so each singleton
column contributes k names. The same argument at B identifies
the same three parts. This propagates along every walk. On an
odd cycle take $R=P$. The sets $H_A$ avoid R and have size b,
and any column supplies the pin.

Conversely [the three-column identity](#the-three-columns-force-the-entire-split)
gives $R\subseteq L_A$ at every selected row, and visibility
already gives $|H_A|\ge b$. All edges of the witness survive. This
proves both implications.

At four, $b=t+2k=6k-3$. Put $U=A\cup Z$. Every endpoint of a
surviving edge therefore gives
$$
 G(U)=L_A,\qquad G(\bar U)=H_A,\qquad
 |G(U)|=|G(\bar U)|=6k-3 .
$$
Indeed the extra sites in U avoid the whole opposite palette.
There is a further check for each $i\in Z$:
$$
 G(U)\setminus G(U-i)=P_i .
$$
A name in $P_i$ occurs on B+i and so is excluded from $U-i$.
All other names in $L_A$ occur in a different column. Thus the
same k-set can be read as a deletion on either of two six-sets.
Balancing the halves alone would lose precisely this information.

### Where a failed edge spends its loss

The new [split identity](stahl-next/Band-Comparisons.md#one-identity-for-two-kinds-of-exchange)
and the [central implication proof](stahl-next/Central-Cliques.md#using-a-sublist-and-computing-its-price)
suggest charging a failed comparison to the names on which it
fails. Their high and low orientations belong to a different
problem. Here is the calculation for the present one, requiring
no orientation or extension of a name.

For a disjoint pair, even one failing (2), put
$$
 d_A=b-|H_A|,\quad u_A=N-|L_A|-|H_A|,\quad
 e_A=\sum_i(|X_{Ai}|-t),\quad \delta_{AB}=3k-|L_A\cap L_B|.
$$
Let $r_A(c)$ count occurrences of c in the three columns and put
$$
 m_{A|B}=\sum_{c\in L_A\setminus L_B}(3-r_A(c)).
$$
Then
$$
 \boxed{2\delta_{AB}+3d_A=3u_A+e_A+m_{A|B}.}                \tag{3}
$$
Indeed the sum of the three sizes is
$3|L_A|-2|L_A\cap L_B|-m_{A|B}$. The right side of (3) is
nonnegative. The individual terms on the left can have either
sign. In particular one cannot drop a signed term and charge
the other as a loss.

Here is a useful specialization. Preselect rows with $|H_A|\ge b$.
On a pair of these rows the overlap never exceeds $3k$. An edge
is lost precisely when the overlap is at most $3k-1$. At either
end its doubled shortfall is the sum of four nonnegative payments,
$$
 2\delta_{AB}=3(|H_A|-b)+3u_A+e_A+m_{A|B}.
$$
For a shortfall of one, the first two payments vanish at **both**
ends. In exact lists each end then has either one private name in
one column or two private names in two columns each, counting here
only private names of multiplicity below three. The next step is
to check whether those same exceptional names can pay on all
the neighboring pairs that need them.

### A weaker target that still settles the graph question

I would give this route priority over exhausting every abstract
incidence datum. The [free multiplicities lemma](../../papers/08-Graph-Coloring/Optimal-Multicoloring/paper.tex)
classifies optimal colorings at one common ratio. The product P here
also has factors with an extra point. Use the mixed-ratio
[full-class proof](#the-full-classes) to apply the same operation
at a smaller fold.

**Every partition must fail.** Suppose $k\notin M$ and P has a
$(4k-3)$-fold coloring on $12k-6$ names. Index the factors by j
and write them as $KG(12b_j+\epsilon_j,4b_j)$, with
$\epsilon_j\in\{0,1\}$. In each factor independently choose twelve
labelled blocks of size $b_j$, leaving the extra point aside when
present. Send each four-set of labels to the tuple of unions.
**For every such choice and every ordering, all 220 graphs (2)
of the restricted coloring are bipartite.**

To prove this take
$$
 Y=\prod_j KG(3b_j+\epsilon_j,b_j).
$$
At fold k it cannot be colored with 3k names. Indeed it is vertex
transitive and contains a triangle. Equality requires full classes
and exact coverage everywhere. The walk proof works verbatim with
subset sizes $b_j$, including size one. All full classes come from
exact factors. Exchanging two points of a subset forces equal
multiplicities within each such factor. Hence k would belong to M.

Now map the entire [shared-center construction](#a-common-center-in-every-rank)
for this Y to P, fixing the prescribed diagonal on the center.
Y is connected since each factor has a common neighbor for every
pair of vertices. In each factor extend the coordinate coloring
of Y to the fresh triangle vertices by taking any disjoint
$b_j$-set outside the two endpoint lists. For each Z and pin z
independently identify its coordinate alphabet with the three
blocks of Z and the spare point if present, sending the root
list onto the z block. At entry A add the blocks of A. This is
a homomorphism by the construction's edge rules. Pulling the
cheap coloring back, one successful test would color Y with 3k
names, a contradiction.

Thus a single abstract center failing visibility might have no
extension even to the neighboring partitions of one product.
Conversely **one** successful partition in each hypothetical
cheap coloring suffices. The quantifier over the partitions is
where the product gives us more than the single-center problem.

### A quantitative test on all restrictions of the product

Keep the same hypothesis. For $0\le a\le4$ set $n=12-a$.
In coordinate j retain **any** $nb_j$ points, chosen independently.
Let X be the product of the four-block-size subset spaces on
these retained grounds, with uniform measure. Write $p_c(X)$
for the fraction of its vertices using name c. Then for any set
T of $ak+r$ distinct names with $1\le r\le nk-6$,
$$
 \boxed{\quad \binom n4\sum_{c\in T}p_c(X)\ \ge\ L_n(r).\quad}       \tag{4}
$$
Here $L_n(1)$ is 35, 30, or 27 according as n is 8, 9, or at
least 10. Also $L_n(2)=70$. For $r\ge3$ put $s=6+r$ and use
$\binom{s}4$ for $s\le n$, and
$\binom n4+(s-n)\binom{n-1}3$ otherwise.

Indeed randomly partition the retained grounds into n labelled
blocks independently in each coordinate. Each individual four-set
is uniform on X. On this diagonal erase T. That leaves $nk-6-r$
names. The sum of erased incidences dominates the deficit, which
is bounded below by the [one](stahl-next/distance.md#theorem),
[two](stahl-next/two-savings.md#theorem) and
[multiple](stahl-next/Multiple-Loss.md#theorem) saving theorems.
Average to obtain (4). No independence between the images of
different four-sets is used.

Two consequences are worth trying immediately.

* Omit one specified point from **every** extra-point factor.
  Every name still has conditional density at least $27/495=3/55$.
  For example a name cannot be supported on the union of one
  specified point star per extra-point factor. The choice of
  points may depend on the name.
* In each exact factor take the $ab_j$ points of highest full-star
  multiplicity. The sum of those multiplicities over all factors
  is at most ak, since those classes vanish on the retained product.
  If equality holds, every remaining class has conditional density
  at least $L_n(1)/\binom n4$ there, for every choice of the other
  retained grounds. More generally sort the conditional densities
  increasingly and apply (4) to every indicated prefix. One
  choice of grounds must serve all prefixes.

The second test is useful even when the first several classes
are only approximately stars. It bounds their **combined** mass
away from their putative centers. An unconditional estimate of
their densities on P misses this restriction.

### Four successive restrictions cost a positive amount even at equality

There is a strict version at the point where (4) would have
$r=0$. Fix four ordered blocks in every coordinate and a spare
where appropriate. Randomly partition the remaining eight blocks'
worth of points. Choose disjoint groups $T_1,\ldots,T_4$ of k
names each, before the random completion. Write $I_j$ for the
total incidences of $T_j$ on diagonal sites avoiding the first
j labels. Then
$$
                       \sum_{j=1}^4 \mathbb E I_j\ge1.             \tag{5}
$$
Otherwise one completion has zero total. Each successive deletion
loses at least the designated group among names still present,
because scalar optimality leaves no room for further losses at
any earlier step. More explicitly, after j deletions the first
j groups are absent and at least $(12-j)k-6$ names remain.
This is exactly the [four-deletion case](#three-successive-deletions),
contradicting failure on every partition. The inequality already
holds before averaging, and the groups can then be chosen after
seeing the completion.

In particular the top-block bound at $a=4$ improves to **$4k-1$**.
If the $4b_j$ heaviest points in each exact factor carried $4k$
full stars altogether, split them arbitrarily into four blocks.
Each block carries at most k by the one-block bound, hence exactly
k. Using those stars in (5) makes every term zero.

This suggests an optimization problem. Price assigning c to stage
j by its expected number of occurrences off the first j labels.
With the blocks fixed, the least left side of (5) is a minimum-cost
assignment with four capacities k and capacity one per name.
The integral optimum follows by making k copies of each stage and
using bipartite matching. The missing estimate is to choose the
blocks and bound this minimum below one from the total deficit
budget, **or** prove structure in the case when it stays at least
one. Matching by itself supplies no such estimate.

### What averaging forgets

The [all-site comparison calculation](stahl-next/Critical-Patterns.md#a-test-for-any-partial-family)
uses actual name patterns in a linear alternative. For the new
edge test a direct relaxation to fractional masses on those
patterns already has a problem, even if every pattern used is
an honest intersecting family.

At $k=1$ order five distinguished letters. Give a four-set the
first distinguished letter it contains, or a sixth color when
there is none. This is a proper coloring, and every relabeling
passes by four deletions. Average over all permutations of the
twelve letters, retaining six units of total mass on color
supports. Interpret union and joint-hit counts by summing the
mass of individual supports hitting the indicated families.
Every site has demand one exactly. Yet **no edge passes (2)
on the averaged readings**.

Indeed for any fixed disjoint A,B outside Z, put the first two
distinguished letters in Z, the third in A, and the last two
outside $A\cup B\cup Z$. The third color occurs once among the
three lifts of A and never among those of B. Thus $m_{A|B}>0$
on a positive fraction of the permutations. Formula (3) is
linear in these joint-hit readings, and a passing edge would
require this loss to vanish. This example also works after
adjoining full stars, $k-1$ per letter. Every component coloring
passes, while the average fails on every pair. A proof that
uses mixtures must retain a choice of comparisons conditional
on the component or exploit integrality before averaging.

### How scarce can the choice of Z be?

At $k=1$ take the priority coloring in the averaging example.
Exactly the ten triples of distinguished letters work. Each works
by the four-deletion proof, taking the three designated centers
first. Conversely any outside letter z which is undistinguished
must use the sixth color on every selected A+z: a center color
there would force one point into every A. Hence every A consists
of undistinguished letters and avoids z. Only six are available,
whose disjointness graph on triples is a matching.

In the initial three-block example **only the triple of centers
works**, for any tie rule. If a leaf z belongs to Z its fixed
column cannot be a center color for the same reason. A leaf
color from another block requires each A to use two of the
three leaves there, excluding disjoint partners. Its own leaf
color requires A to meet the other two leaves of its block.
Choosing one such leaf two-colors the graph, also impossible.
The center triple works by the transversal proof.

As a numerical check I ran (2) on all 184,800 pairs for each
example. With increasing block priority in the second example
there were respectively 1,400 and 2,160 passing edges across
all Z, but only ten and one choices with an odd cycle. These
counts are illustrative. The proofs above do not depend on
the enumeration. A search maximizing the total number of
passing edges could prefer the example with fewer usable triples.

## Simultaneous exchange across partitions

Jason Gray and Nick Etz, with OpenAI research assistance. 28 December 2026.

The [every-partition theorem](#a-weaker-target-that-still-settles-the-graph-question)
can be strengthened. We can force the same outside lists on rows
which never occur together in any twelve-block partition. In a
hypothetical failure, the two sides of the resulting bipartition
can be read simultaneously at the first failure of synchronization.

### One exterior, all interior partitions

Suppose a gap k admits a cheap coloring F of P. Trim to exact lists
of size $t=4k-3$ on $\Omega$ of size $12k-6$. Use the same factors
and indices j as in the every-partition theorem. In each coordinate
fix an interior of size $9b_j$ and let the exterior be the remaining
$3b_j+\epsilon_j$ points. Put
$$
 Q_*=\prod_j KG(9b_j,3b_j),\qquad Y=\prod_j KG(3b_j+\epsilon_j,b_j).
$$
A row A is a vertex of $Q_*$. Write $F_A(y)=F(A\cup y)$ with unions
taken coordinatewise. For an arbitrary tuple of grounds W, let G(W)
be the union on **all** product vertices inside W. Put
$$
 H_A^*=G(\text{interior}\setminus A).
$$
This includes the old opposite union for every partition displaying A.
For a fixed set R of 3k names let D be its complement. Call A eligible
when
$$
                 |H_A^*\cap D|\ge6k-3.                          \tag{6}
$$
Use the induced disjointness graph on eligible rows. An anchor is
an eligible row whose three portions $F_A(y_i)\cap R$ partition R
into k-sets for some triangle $(y_1,y_2,y_3)$ of Y.

**Simultaneous exchange theorem.** Let C be a connected component
with an anchor and an edge. Then C is bipartite. Throughout C,
$$
 H_A^*\subseteq D,\qquad |H_A^*|=6k-3,\qquad J_A=D\setminus H_A^*.
$$
Call y synchronized when $F_A(y)\cap R$ is one common k-set over C.
All three vertices of the anchor triangle are synchronized. For
every y in the closed neighborhood of the synchronized vertices,
$$
 F_A(y)=J_A\sqcup f_A(y),\qquad f_A(y)\in\binom Rk.                \tag{7}
$$
On that neighborhood, rows joined by an even walk give identical
functions $f_A$. At least one neighboring vertex gives different
values on the two sides.

**Proof.** Every $F_A(y)$ avoids $H_A^*$, so eligibility requires
at least k names from R. At an adjacent row the other two vertices
of the anchor triangle exclude their two parts. The third part
is therefore forced in full. Propagate along paths in C. Every
row now sees all of R on the anchor triangle, so $H_A^*$ avoids R.
Each list on that triangle must use $t-k$ names of D. This proves
the assertions about $H_A^*$ and (7) on the triangle.

Suppose y is synchronized. For a triangle $yuv$ the portions at
u and v avoid the common set at y, since every row has a neighbor.
On every edge of C the portions at opposite ends and opposite
columns u,v are complementary in the remaining 2k names. Thus
they have size k and even walks identify them within each column.
The full D part is forced. Every edge of Y lies in a triangle, so
this proves (7) on the stated neighborhood.

If C were nonbipartite, all its rows would be joined by even
walks. Synchronization would propagate through the connected
graph Y and give a k-fold coloring on R by comparing adjacent
rows. This contradicts $k\notin M$ by the full-class argument.
For the same reason the synchronized set is proper. Its first
neighbor outside it separates the two sides, as asserted.
Beyond this first boundary the two excluded k-sets can differ.
The complement argument cannot simply be repeated there.

### Why the union of the frames matters

Fix the same three exterior blocks, forming a triangle in Y, and
vary the interior partition. Take the union of all passing edges
of (2), identifying rows by their actual interior subsets. At
every endpoint the singleton names in the three lists recover R.
The row is literally the same in every frame displaying it. Hence
R is constant on each connected component of this union. Every
endpoint is eligible for its R and is an anchor. The theorem
therefore gives **one bipartition on the entire union**, even after
adding all paths through further eligible rows for the same R.
For these additional rows the witnesses for (6) can themselves
come from different partitions. In fact any single eligible
anchor with an eligible neighbor is enough to start the theorem.

There is a concrete distinction between the new test and a
single diagonal. An ordered family of rows lies in one common
interior partition with the same abstract labels exactly when
every membership pattern on those rows has count $b_j n_\sigma$
in coordinate j with the same integers $n_\sigma$ in all
coordinates. Necessity follows by counting blocks, and sufficiency
by cutting each pattern class into blocks. This includes the empty
pattern.

For example index five rows cyclically. On nine labels take one
label per nonconsecutive pair of indices and one extra copy of
each of two disjoint nonconsecutive pairs. Add a singleton at the remaining index and one empty label. More explicitly use the pairs
$02,13,24,30,41$, repeat $02,13$, add the singleton $4$ and
one empty label. A second pattern repeats $13,24$ instead,
with singleton $0$ and one empty label. Both give five triples
with consecutive triples disjoint. In a coordinate of block size
$b\ge2$ superpose one copy of the first pattern and $b-1$ of the
second on disjoint grounds. The count of pattern $02$ is $b+1$.
In other coordinates repeat the first pattern as needed.
Every consecutive pair lies in some frame, but the cycle does
not lie in any single frame. This is a geometry example only.
It makes no assertion that these five edges pass for a coloring.

### The first disagreement is an exact-factor exchange

Retain C and its anchor triangle. Order the three vertices of
an exterior triangle as columns. Every such ordered triangle
can be reached by successive transpositions of points within
one coordinate, using its spare point when present. Indeed an
ordered triangle in a coordinate is a labelled partition with
at most one spare. A synchronized triangle is one whose three
vertices are synchronized. It assigns a partition of R, since
opposite rows along an edge have disjoint portions at distinct
columns.

In an extra-point coordinate, moving one point to the spare
position and the spare into its place changes only one vertex
of the triangle. The two unchanged columns force the third by
complementarity at a neighboring row. Thus **every** ordered
triangle on the same exact-coordinate blocks is synchronized
with the same partition, since spare swaps generate all the
permutations in that coordinate.

Some triangle is not synchronized, since every exterior vertex
lies on a triangle. Travel from the anchor to a first such
triangle using spare moves wherever possible. The last step is
an exchange between two blocks of one exact factor. Let w be
the unchanged vertex, u,v the two new ones, and let K be R
minus the common portion at w. Its size is 2k. If U and W are
the portions at u on the two sides of C, then the array is
$$
 \begin{array}{c|cc}
    &u&v\\\hline
  + & U & K\setminus W\\
  - & W & K\setminus U
 \end{array}
 \qquad |U|=|W|=k,\quad U\ne W .
$$
This follows from (7) and complementation across each edge.
Consequently each name of $U\setminus W$ occurs on both new
lifts of every positive row and neither lift of any negative
row. The reverse holds for $W\setminus U$. Both differences
have the same positive size. The names are common across the
whole component. In the notation of (3) these are double
occurrences, with opposite ownership on the two sides.
Thus the first separation cannot be a collection of unrelated
private choices on the different edges.

### A stronger assignment bound from all one-block choices

There is a separate arithmetic gain, even without finding an
anchor. Charge any collection of names supported inside point
stars to one containing star each. No such charge can use an
extra-point coordinate, since omitting the point makes its
conditional density zero in (4) with $a=0$. Write $w_{ji}$ for
the charges at point i of exact coordinate j, in decreasing
order separately in each coordinate. Define
$$
 U_a=\sum_j\sum_{i\le ab_j} w_{ji}\qquad(1\le a\le12),
 \qquad s_j=w_{j,b_j},\qquad S=\sum_j b_j s_j .
$$
Then
$$
 U_1\le k,\quad S\in M,\quad S\le k-1,\qquad
 \boxed{U_a\le k+(a-1)S\le ak-(a-1).}                         \tag{8}
$$
Indeed remove the heaviest block in each exact coordinate,
and any block and spare elsewhere. On the eleven remaining
blocks every charge on a removed point vanishes. The scalar
price forces $U_1\le k$. Now $S\le U_1$ and the gap excludes
$S=k$. Every further block contributes at most S. This uses
the freedom to choose the *same heaviest block* on all
coordinates, followed by the arithmetic of its last ranks.
In particular the four-block bound is $4k-3$ and the argument
works for partial stars as well as full ones.

Here is a normalization of what the other classes must do.
Put $\ell=k-S\ge1$, $p_{ji}=(w_{ji}-s_j)_+$ and
$q_{ji}=(s_j-w_{ji})_+$. Denote their totals by p and q.
Because all positive excesses occur in the first block,
$p=U_1-S\le\ell$. The number m of uncharged names and their
required coverage at a product vertex x satisfy
$$
 m=12\ell-6-p+q\ge11\ell-6+q,\qquad
 \text{coverage at }x\ \ge\ 4\ell-3+q(x)-p(x),               \tag{9}
$$
where point weights are summed over x. These follow by
subtracting even the maximum possible contribution of the
charged names. Conversely a cover meeting these demands,
together with the indicated full stars of weights w, gives
a cheap coloring. Thus it is legitimate to complete partial
stars for this reduction.

At a least failing gap for the fixed P every exact coordinate
has a zero weight. Otherwise complete the assigned stars and
subtract a whole layer in that coordinate, obtaining a smaller
positive gap with a cheap coloring. Positivity follows from
the palette size and the gap property follows by additivity.
If $\ell=1$, then $S=k-1>0$ since the first gap is excluded.
Consequently $q\ge1$. So even with all possible charges a
least failure has at least six uncharged names. In the case
$\ell=1,p=1$, deleting a heaviest block leaves an **exact
weighted price** on every eleven-block diagonal. All the
positive excess is gone, no hole is removed, the demands
are $1+q(E)$ with q grouped by blocks, and there are exactly
$5+q$ uncharged names. This last conclusion is a constraint
on the same families over all such diagonals.

### A topological obstruction to the last seven names

In fact **at a least failing gap, at least eight names remain
uncharged**, even if all partial stars are charged. The relevant
point of topology is that a seven-coloring at equality can be
forced to leave just one specified color on one side. An unused
letter in an exact coordinate then raises the demand on that side.

Here is the precise auxiliary fact. Consider a product of Kneser
graphs of subset sizes $r_j$ on at least $2r_j+5$ points each.
It needs at least seven colors. In a seven-coloring, even one
allowing lists of size at least one, choose a distinguished color
and six others. There is a positive and a negative side consisting
of all tuples selected from opposite open hemispheres in the Gale
construction, such that the positive side sees all six other colors
and the negative side can use only the distinguished color.

Indeed use the [alternating moment curves](#the-first-gap-never-obstructs)
on $S^5$ with $2r_j+5$ points per factor. The at most six polynomial
sign runs give at least
$\lceil(2r_j+5-6)/2\rceil=r_j$ positive readings after alternation
and perturbation at zeros. Ignore any additional points. Let
$U_c$ be the open set of normals at which some positive tuple uses
c. The two sets $U_c,-U_c$ are disjoint by cross-disjointness.
Let $w_c$ be distance to the complement of $U_c$, and put
$g_c(x)=w_c(x)-w_c(-x)$. For the six other colors apply
Borsuk–Ulam to the five differences from the first of their
$g_c$'s. Their common value cannot be zero, since then both
sides would have only the distinguished color available. Reverse
the normal if necessary. The six positive values give the claim.
The same argument with a dummy seventh color proves the lower bound.

Apply this to (9). If $m\le7$ then $\ell=1$ by (9).
Delete the p positive excess points ($p\le1$). All remaining
vertices need at least one uncharged name. The extra-point
factors have $12b_j+1\ge8b_j+5$ points. In exact factors
$b_j\ge2$ since 1 is absent from M. They have at least
$12b_j-1\ge8b_j+5$ points left. Hence $m\ge7$.
For $m=7$ we have $q=1+p>0$. Choose a hole point i and also
set it aside before making the hemisphere construction. Even
$12b_j-2\ge8b_j+5$ in its coordinate. At the resulting normal
take any negative tuple. In the coordinate of i exchange one
of its selected points for i. It is still disjoint from **every**
positive tuple because i was set aside from the entire
construction. It avoids all excess points and its uncharged
demand is at least two. All six other colors are forbidden.
This is impossible.

The same proof works without minimality whenever $\ell=1$ and
$q>0$. For arbitrary m it gives another simultaneous restriction.
On the grounds omitting the excess and a chosen hole, **every
choice of six uncharged colors** has a pair of opposite hemispheres
on which all six are absent, or else there is a hemisphere using
all six and a lifted opposite vertex requiring two of the other
$m-6$ colors. Only at seven does the latter alternative contradict
cardinality immediately.

### A simultaneous test on every pair of residual names at eight

Here is a stronger form of the preceding alternative. Suppose
$\ell=1$ and reserve, in addition to all excess points, a set
of hole points of total weight at least $m-6$. Require at most
$4b_j-5$ points set aside altogether in each exact coordinate.
Use arbitrary Gale configurations as above on the remaining
grounds. One may use all remaining points provided every open
hemisphere contains at least the required subset size.

For **every** six uncharged names there is a normal for which
none of those six occurs on either side. Indeed repeat the five
difference equations. If all six values are positive after a
choice of sign, replace entries of a negative tuple to include
every reserved hole point. There is enough room in each coordinate
and the tuple still avoids every positive tuple. Its demand is
at least $1+m-6$, whereas just $m-6$ names remain. This proves
the assertion.

At $m=8$ the reservation is automatic. Equation (9) gives
$\ell=1$ and $q=2+p$, so choose at most two hole points of total
weight at least two. Together with the possible excess this
uses at most three points, within the allowance even at $b_j=2$.
It follows that **every prescribed pair of uncharged names
occurs alone on opposite sides**. Every tuple on one side has
the first as its only uncharged name and every tuple on the other
has the second, up to reversal. This follows from positive demand
and disjointness. No tuple on either side can hit a remaining
hole point, since that would require two uncharged names.

In particular, in the case $p=1$, if one hole point is left
unreserved and included among the Gale points, the normal must
be perpendicular to its vector. Otherwise a tuple on one side
can include that point. A hole of weight greater than one is
still one point for this geometric constraint. In general the
unreserved hole vectors must all lie in a common hyperplane
at such a two-name witness. Each choice of the distinguished
pair can have its own normal.

### A limitation of small exchange patches

The proposed square experiment has an exact blind spot. Suppose
in one coordinate of a collection of frames, any two versions of
the block with label i intersect, for every i. A sufficient
condition is that every version keeps more than half the points
of a fixed reference block. Then the graph induced by all the
displayed diagonal vertices maps back to $KG(12,4)$ by the
four labels. Indeed different label sets cannot represent the
same tuple: a label in the first but absent from the second
has a block in the second frame meeting its first version,
contradicting equality of the unions. And two sites sharing a
label intersect in this coordinate. Consequently any failed
abstract coloring would copy unchanged across this entire patch,
including all its cross-edges. In particular an untouched
coordinate defeats an attempt to obtain a strictly stronger
test by comparing only the displayed diagonal sites.

There is no conflict with (6). That test also reads off-frame
sites on the full retained products, and the exterior argument
uses all triangles, including orientations far from the initial
one. For single-point swaps between blocks, a row containing
neither label keeps its three lifts, but its *diagonal* opposite
union can change. Swapping individual points need not permute
the four-block unions. Passing to $H_A^*$ removes precisely
this dependence on how the complement is partitioned.

### Remaining question after simultaneous exchange

The missing implication is existence of a useful anchor and
a nonbipartite eligible component for some exterior, or a
contradiction to the two-sided exchange array for every possible
choice. A sharp negative answer would require an actual cheaper
product coloring. Neither a failed patch nor a pair of abstract
functions on a bipartite component supplies one. For the arithmetic
approach the smallest remaining number of uncharged classes is
eight as a lower bound only. The pair test requires the same
eight classes to realize all 28 opposite pairs for every allowed
choice of the reserved letters and placements.

### One fixed local coloring problem at eight

The smallest remaining case has a consequence with **no monoid
parameter**. If $m=8$ in (9), then $KG(29,12)$ has a proper
coloring on eight names in which the **open** neighborhood of
each vertex sees at most five names. Equivalently every 17-set
sees at most five names on its 12-subsets. There is a stronger
statement: for every ordering of the 29 points, every pair of
colors occurs alone on opposite open hemispheres of the alternating
moment curve in $S^5$.

To see this, delete the possible excess point and reserve at most
two hole points of total weight at least two, as above. On the
remaining product all uncharged lists are nonempty. At any vertex
x replace entries by the reserved holes, retaining the subset sizes
and inserting every reserved point. This new tuple is adjacent to
every old neighbor of x **in the remaining product**, since no
such neighbor can touch a reserved point. It needs at least three
uncharged names. Thus its old open neighborhood sees at most five.
The same reasoning for a reservation of weight w gives the bound
$m-(4\ell-3+w)$ whenever the positive excess points are deleted
and the reserved points fit. In particular reserving all three
units when $p=1,m=8$ gives four if the available grounds still
support the desired map.

Here is a single homomorphism into the remaining product. Put
$b=3u+v$ with $0\le v<3$ in one coordinate. On $KG(29,12)$
take u copies of the natural list and, if v is positive, one
copy descended to size $4v$ by two-name descent. The number of
points needed is
$$
                    29u+8v+5\mathbf1_{v>0}.
$$
At b=1 this is 13 and the factor must have the extra point.
At b=2 it is 21. For $b\ge3$ it is at most $12b-3$, since
$7u+4v-5\mathbf1_{v>0}\ge3$. All coordinates therefore fit
after the deletions. Take these maps together and pull back
the uncharged lists. Trim to a single color arbitrarily. The
open-neighborhood bound survives.

For any ordering, any positive-side family in the 29-point Gale
construction lies in the open neighborhood of any negative-side
vertex. Thus six colors cannot occur together on one side.
Applying the five difference equations to any six colors proves
the assertion about the complementary pair, even after trimming.
In particular no color can be dropped in any such trimming.

One can often use $KG(21,8)$ instead. Copies at sizes 8 and 4
cost $21\lfloor b/2\rfloor+13(b\bmod2)$. At b=3 this is 34,
requiring at most two deletions in an exact coordinate. All
other b fit under the previous three-deletion allowance.
For $p=0$ this gives the smaller test unconditionally.

The finite target is to forbid that **eight-name** local coloring.
A proof would remove $m=8$ only. For context, the balanced
complete bipartite subgraph forced by [Simonyi and Tardos](https://arxiv.org/abs/math/0407075)
at chromatic number seven gives a side of size four. A bound
of five on an open neighborhood does not contradict it. The
[equality result for complements of line graphs](https://arxiv.org/abs/2003.08255)
applies to rank two and does not give the assertion at rank twelve.

## Removing colors by closing under the marks they request

Jason Gray and Nick Etz, with OpenAI mathematical assistance. 28 December 2026.

**Eight residual names require all hole weight at one point.** The local coloring test
retains which names are absent on a neighborhood. There is more
information in the original product: one may lift different
vertices using different subsets of the reserved points, and the
resulting lists are compatible whenever the chosen subsets are
disjoint. This gives an integral operation on one coloring.

### The closure lemma

Let X be a finite graph and H a finite set of marks of unit weight. At every vertex x and every subset S of H
suppose there is a list $F_x(S)$ in one palette with
$$
 |F_x(S)|\ge t_x+|S|,\qquad
 F_x(S)\cap F_y(T)=\varnothing
 \quad(x\sim y,\ S\cap T=\varnothing).
$$
Here $t_x$ is nonnegative. Delete **any** $|H|$ palette names.
The remaining names suffice to give x a list of size $t_x$,
disjoint across edges. No nesting among the lists is required.

Label the deleted names $c_i$ bijectively by the marks.
At x begin with $S_x=\varnothing$. Whenever the current list
contains a deleted name whose mark is outside $S_x$, adjoin that mark
and consult the new list. Retain every mark once requested,
even if the new list ceases to meet its bundle.

For adjacent x,y the two growing sets stay disjoint. Interleave
the steps in any order. If x first asks for a mark already at y,
the present list at x and the earlier requesting list at y both
contain its name. Their indexing subsets are disjoint by
monotonicity of the histories, a contradiction. Thus the terminal
lists are disjoint across edges. At x at most $|S_x|$ of its
terminal names are deleted, proving the claim after trimming.

For a mark of weight greater than one, the same argument removes
one name per distinct point, leaving its extra weight available
when requested. Assigning several names to a single point would
invalidate the first-collision argument: two neighbors could
request the same point through different names.

### A necessary concentration of the holes

Apply the lemma to (9) with $\ell=1$. Remove the at most one
excess point and reserve a set H of distinct positive-weight
hole points. In each exact coordinate require the number of
removed and reserved points together to be at most $4b_j-5$.
The remaining product X needs at least seven colors by the
hemisphere argument. For a vertex x of X insert the points
of S in their respective coordinates, dropping the same number
of original entries arbitrarily within each coordinate. Use
the uncharged list at this lifted vertex. It has size at least
$1+|S|$ and gives precisely the cross-disjointness required
above. Consequently
$$
 m\ge7+\sum_{j\ {\rm exact}}\min(d_j,4b_j-5-p_j),                 \tag{10}
$$
where $d_j$ counts distinct holes and $p_j$ counts excess points
in coordinate j. Choose H by filling the indicated capacities.

In particular at eight names $\ell=1$ and $q=2+p$. Any two
distinct holes fit, even in a single coordinate of size parameter
two. That would leave six colors, impossible. Hence one point
carries weight $2+p$. At a least failing gap, a coordinate
with $s_j>0$ must have a zero weight, so all other $s_j$ vanish,
and the single positive $s_j$ equals $2+p$. In particular
$$
                   k=1+(2+p)b_j .
$$
This removes the eight-name case at every other gap. More
generally when all holes fit, the repeated mass
$q-\sum d_j$ must be at least $1+p$. For example, at nine
names with $p=0$ three distinct holes already give a contradiction.

### At one hole the right local problem is reversible

Suppose $\ell=1$ and one exact-coordinate point z bears all
hole weight q. In particular $q=2+p$ at eight. Write $D_x$
for the positive excess at x, either zero or one, and
$m=6+q-p$. Use the full product P. Put
$$
 U=\{x:z\notin x,\ D_x=0\},\qquad W=\{x:z\in x\}.
$$
Membership refers to the relevant coordinate. Then existence
of the uncharged cover in (9) is **equivalent** to existence of
a proper ordinary coloring c of the induced graph on U, with
at most m names, satisfying for every $w\in W$
$$
       |\{c(x): x\in U,\ x\sim w\}|\le 5-p+D_w .                \tag{11}
$$

Indeed trim the lists on U to singletons. The neighbors there
must leave room for $1+q-D_w$ names at w, giving (11).
Conversely choose any such list from the complement of those
neighbor colors. All w share z and hence are mutually nonadjacent.
The remaining vertices have zero uncharged demand. Appending
the assigned full stars now gives the actual cheap coloring.
This explains why it is unsafe to count repeated marks as
different points in the closure lemma.

For $p=0$, (11) tests more than the ordinary open neighborhoods
in U. In the coordinate of z, of subset size r and original
ground size 3r, the unmarked ground has $3r-1$ points but the
tested box contains **2r** points. An ordinary unmarked neighbor
test would use $2r-1$. In each other coordinate the box is the
complement of one vertex. Every box of the indicated sizes is
tested.

### A finite route to a negative answer with no prescribed palette size

Fix any $b\ge2$, and write
$$
 L_b=\prod_{i=1}^{b-1} KG(12i+1,4i),\qquad
 X_b=KG(12b-1,4b)\times L_b .
$$
If $X_b$ admits **any** proper coloring seeing at most five
names in each product of an $8b$-set and $(8i+1)$-sets in the
respective grounds, universal realizability fails for $M=b\mathbb N$.
There is no bound of eight on the number of names here.

Indeed take q positive so large that $6+q$ covers the palette.
Use $k=1+qb$, put q copies of each exact star except z in the
canonical product for this monoid, and use (11) with $p=0$.
There are $(12b-1)q+6+q=12k-6$ names. A vertex off z gets
$4bq+1$ names and one through z gets $(4b-1)q+1+q$.
Both equal $4k-3$. This works for **all** sufficiently large q
with the same ordinary coloring. Conversely any failure with
that star prescription gives the stated ordinary coloring.

At $b=2$ this is one finite coloring problem on
$KG(23,8)\times KG(13,4)$ with $16$ by $9$ boxes.
Even a coloring of $KG(13,4)$ seeing at most five names on
every nine-set would suffice by projection. The converse to
that last shortcut is not asserted.

### One monoid-independent box test for every concentrated profile

The following test retains the enlarged neighborhoods even when
the hole factor and the excess factor are different. In the
one-hole situation (11), assume $\ell=1$ as there. Put
$$
 B=KG(21,8)\times KG(13,4).
$$
Then B must have a proper coloring with at most m names seeing
at most five names in **every 15 by 9 box**. The first side is
two points larger than an ordinary neighbor ground. This also
holds with 22 in place of 21 unless the exact factor of index
three has to avoid both special points.

Here a box is the set of product vertices contained coordinatewise
in fixed grounds of the two indicated sizes. To prove the assertion
send a vertex $(S,T)$ to each original coordinate of index $b=2u+v$,
$v\in\{0,1\}$, using u disjoint copies of S and v copies of T.
At $b=1$ the factor has an extra point and uses just T.
At $b\ge2$ the cost $21u+13v$ is at most $12b-2$ since
$3u-v\ge2$. Thus the map avoids the hole and any excess, landing
in U. With 22 the required inequality is $2u-v\ge2$ and only
$b=3$ needs the indicated exception.

On a fixed box the union in that coordinate has size at most
$15u+9v\le 8b$ for $b\ge2$, and at most 9 for $b=1$.
Consequently one can choose a **single** w in W disjoint from
the entire image of the box: take $4b$ points outside each union,
including z in its coordinate. Apply (11). This simultaneous
choice is stronger than choosing a different neighbor for each
site. If the excess is present, w can also avoid it whenever
the union in its coordinate has size at most $8b-1$. Thus
for $p=1$ the bound improves to four if the excess coordinate
has index other than three.

There is a useful restriction on any attempted solution to
this finite problem. In $KG(21,8)\times KG(13,4)$ use arbitrary
alternating orders on both grounds. If all boxes see at most
five colors, every six colors can be simultaneously avoided
on two opposite open hemispheres by the five difference equations.
At eight names this forces every prescribed pair alone on the
two sides. This does not by itself force
the two sides to remain monochromatic when enlarged. The extra
two slots are available for testing the box bound, not for
preserving the original witness.

## A local criterion for every persistent obstruction

There is an exact way to remove the palette bound even without
any hypothesis on the sorted charges. It works in all ranks.
Keep P, d, g and B from the decision theorem and fix **any**
generator b and any point z of its exact coordinate. Let U be
the induced product avoiding z. Call the intersections with U
of open neighborhoods of vertices through z the boxes. In the
chosen coordinate their grounds have size $2db$ out of $3db-1$.
Elsewhere they are ordinary complement grounds.

Fix $0\le h<g$, set $s=d-1-\mathbf1_{h=0}$, and put
$t_k=d(k-1)+1$. The following are equivalent.

* P has a $t_k$-fold coloring on at most $3t_k+s$ names at some
  positive $k\equiv h\bmod g$.
* For some such k, U has a $t_k$-fold coloring with **no palette
  bound** seeing at most $2t_k+s$ names on each box.
* P has the stated global coloring at **every sufficiently large**
  k in that residue.

Restriction gives the second assertion since all names at the
opposite vertex are excluded from the entire box. Conversely,
write t for the local demand and C for the size of the union
of all local lists. Choose any integer
$L\ge\max(0,C-3t-s)$. Pad the palette to $3t+s+L$ names.
At every vertex through z choose $t+L$ names outside the
corresponding box union. All these vertices are independent.
Append L new copies of every point star of the chosen coordinate
except z. The resulting demand is $t+Ldb$ everywhere and the
cost is
$$
 3t+s+L+L(3db-1)=3(t+Ldb)+s.
$$
Adding generator colorings shifts the block by any member of M,
giving the third assertion by cofiniteness after division by g.
The last implication is immediate.

Thus for four prices outside the multiples of g the threshold
is exactly $2t+3$. Within the zero residue this test uses
$2t+2$, since it detects a strict saving even at a member of M.
A sporadic gap divisible by g must still be tested at its own
block with $s=3$. There the same restriction and extension with
$L=0$ give an equivalence if one retains $C\le3t+3$.

### Reducing the monoids that must be tested

If $M\subseteq M'$ then $P_{M'}\to P_M$ by the upper bounds
on each defining factor. Hence failure at k passes to **every**
extension still omitting k. In particular, for a gap with
$g\nmid k$, choose a prime power $a\mid g$ with $a\nmid k$.
It suffices to look for persistent gap failures among
$a\mathbb N$ for prime powers a. In this test U is simply
$$
 KG(3da-1,da)\times\prod_{i=1}^{a-1}KG(3di+1,di).
$$
The assertion concerns counterexamples to universality. Success
of the local test on the extension need not transfer back to M.

There is also a reduction covering **all** gap failures. Adjoin
all integers greater than k, then enlarge maximally while
omitting k. In the resulting monoid exactly one of $x,k-x$
belongs for $0<x<k$, except that $k/2$ is absent for even k.
Indeed both cannot belong. If both were absent, take the largest
such missing integer y strictly greater than $k/2$. Then
$y+m$ belongs for every positive member m. Otherwise it cannot
equal k, and if smaller than k its complement would belong by
maximality of y, forcing $k-y$ to belong by addition. Since
$2y>k$, adjoining y alone is possible, a contradiction.
These are the symmetric and pseudo-symmetric numerical semigroups
with Frobenius number k. So even a counterexample with infinitely
many gaps would give a cofinite counterexample with this precise
pairing of block indices.

## Simultaneous boxes with arbitrary hole multiplicities

Return to (9), put $t=4\ell-3$, and let $F_x$ be the uncharged
lists. In **every** box A of side sizes $8b_j+\epsilon_j$ one has
$$
 \left|\bigcup_{x\subseteq A} F_x\right|
       \le 2t+3+q(A)-p(A).                                    \tag{12}
$$
Here containment is coordinatewise and the weights are summed
over all points of the indicated grounds. Indeed the opposite
vertex is the coordinatewise complement of A. Subtract its
demand from $m=3t+3+q-p$. The bound remains valid for negative
demand. In particular for any two disjoint x,y inside A the
union on the whole box has at most three names outside
$F_x\cup F_y$. All exact points in A are used by x and y
together, and no extra-point coordinate carries a charge.

There is an exact accounting for how the three units change
under overlapping partitions. Write $e_x=|F_x|-t-q(x)+p(x)$,
and let $D_A$ be the palette omitted on A after also removing
the list at its opposite vertex w. Then
$$
 \left|\left(\bigcup_{v\subseteq A} F_v\right)
                 \setminus(F_x\cup F_y)\right|+|D_A|
                  =3-e_x-e_y-e_w .
$$
Indeed the five sets in this count (the three vertex lists,
the extra union names, and $D_A$) partition the palette.
In particular **the same** $D_A$ must be omitted at every split
of A, including all choices of the unused points in its slack
coordinates.

### A test covering every residual palette through nine

First put back the p excess names as actual stars, treating
them as part of the lists. Their new palette size is $m+p$,
and (12) now holds with zero excess. If every exact coordinate
has $d_j\le4b_j$ distinct holes, remove all hole points from
the grounds. On the remaining product we get a t-fold coloring
seeing at most $2t+3$ colors on every box of the original side
sizes. Indeed the original complement contains all holes at
once. This is a necessary condition even for many different
positive weights. No extension over partially marked vertices
is assumed.

In particular suppose $\ell=1$ and each $d_j\le3$. There must
be a proper coloring of
$$
 KG(21,8)\times KG(33,12)\times KG(13,4)
$$
with at most $m+p$ colors using at most five on every
**16 by 24 by 9** box. For each index $b\ge2$ write
$b=2u+3v$ with $u,v\ge0$. Take u disjoint copies of the first
set and v of the second. This costs $12b-3(u+v)\le12b-3$
points, and every box uses at most $16u+24v=8b$ points.
At index one use the last set. Enlarge each image ground to
the required box size and apply the preceding result.

For $m\le9$ at a least failure we have $\ell=1$ by (9), and
(10) gives $\sum_j\min(d_j,4b_j-5-p_j)\le2$.
A coordinate with more than two distinct holes would therefore
have to have $b_j=2$ and $p_j=1$. In that case $p=1$ and
$q\le4$. Even if all four holes occur there, the following
uniform variant works. Use $KG(20,8)$ in the first position,
with the **same** box sizes. The cost for $b=2$ is now 20
and every other cost only decreases. This proves a common
test through nine with at most ten names. At eight the preceding
two-factor test uses fewer names.

One can retain the original palette and strengthen the local
bound to four when $p=1$ and $d_j+p_j\le3$ everywhere.
Use the 21 and 33 point factors, avoiding both holes and excess,
and test **15 by 23 by 9** boxes. In each exact coordinate the
image uses at most $8b-u-v\le8b-1$ points. Enlarge it to $8b$
points including the excess if present and still avoiding all
holes. Apply (12) directly. In particular this removes the
index-three exception for the four-color bound at eight names
at the cost of a third factor.

For a two-factor version at eight one can instead spend one
more slot of box size. Use the original $KG(21,8)\times KG(13,4)$
and **14 by 9** boxes. With $b=2u+v$, $v\in\{0,1\}$ and $b\ge2$,
we have $14u+9v\le8b-1$ since $2u-v\ge1$. Thus the same
four-color conclusion holds for $p=1$ even at index three.

In fact this gives a nested pair of tests on the **same**
coloring. Every 15 by 9 box sees at most five and every
14 by 9 subbox at most four.

There is a stronger conclusion using both coordinates. Saturation
is possible only if the excess has index three, since otherwise
the entire 15 by 9 box already has cap four. In that case a
15 by **8** subbox also has cap four. In the excess coordinate
its union uses at most $15+8=23$ points, leaving room to include
the excess in the 24-point ground. The other coordinates still
fit as before.

For each of the five colors take its common points in the two
grounds, regarded as a disjoint union. These five sets cover all
24 points, by deleting one point at a time. At least one set
is empty. Otherwise choose one point per color and avoid all
five choices, possible because the two grounds have spare
capacities seven and five respectively. The resulting vertex
could have none of the five colors. Hence **some color has at
least six common points** across the two coordinates and another
has no common point in either coordinate within this box.

More quantitatively, if exactly h colors have nonempty common
sets, then $2\le h\le4$ since each set has size at most twelve.
Choose one point from each nonempty set. On the subbox avoiding
all these choices only the remaining $5-h$ colors can occur.
For $h=2$ both common sets must be complementary twelve-point
sets, so each of these two colors occurs at just one vertex of
the box. For $h=4$ every such subbox is monochromatic in the
same fifth color. These statements concern one saturated box
and impose no assumption that its common points persist outside it.

### Returning to the original product forces eight common points

In fact if the 15 by 9 box is saturated, a color has **at least
eight** common points there. Use the coloring on U from which
the two-factor coloring was pulled back. Enlarge the image box
to a box of original complement sizes avoiding z and the excess.
In the excess coordinate the 24 points are already specified,
and are precisely the disjoint copies of the two small grounds.
All five colors persist and no sixth can appear by (11).
Deleting any point in this coordinate and putting in the excess
instead gives cap four on the surviving U vertices by (11).

More generally consider any such saturated original box with
excess coordinate of subset size r. Take the common sets of
the five colors **in this coordinate alone**. They cover its
$2r$ points, and at most four are nonempty by the avoidance
argument since $r\ge8$. With at most three nonempty sets the
largest has size at least $\lceil 2r/3\rceil$. With four,
one has size at most two. Otherwise split the ground uniformly
into two r-sets. Each nonempty common set lies wholly on one
side with probability at most
$$
 2\binom r3/\binom{2r}3=(r-2)/(2(2r-1))<1/4 .
$$
Some split cuts all four sets. Complete the halves to adjacent
vertices inside the box by choosing disjoint sets in every other
ground. Neither vertex can use any of the four colors, forcing
both to use the fifth, impossible. Consequently the largest
common set has size at least $\lceil(2r-2)/3\rceil$ in all
cases. At $r=12$ this gives eight. All five colors occur on the
small box, so the eight forced points pull back to common points
of one of its colors.

## Three omissions on every triangle

Jason Gray and Nick Etz, with OpenAI mathematical assistance. 28 December 2026.

Here is another exact formulation. It removes the unknown block,
the full stars, and the vertex demands from the initial search.
The remaining objects are actual independent sets of P. In
particular the same object is used across every partition.

Let $\mathcal T$ be the set of triangles of the canonical product
P. For an independent set I write
$$
 H_I=\{T\in\mathcal T:T\cap I=\varnothing\}.
$$
Allow the empty independent set. Retain only columns with
$H_I\ne\varnothing$, keeping the identity of I even when two
columns agree. A cover of multiplicity s is a multiset C of
these columns satisfying
$$
                 \sum_{I\in C}1_{H_I}=s\mathbf1.               \tag{13}
$$
Every column occurs at most s times. For the moment any rank
d and integer $s\ge0$ are allowed. Put
$f(x)=\sum_{I\in C}1_I(x)$.

**Reconstruction.** For each exact coordinate j there is a unique
nonnegative integral vector $w_j$ with minimum zero such that
$$
          f(x)+\sum_j\sum_{a\in x_j} w_{ja}=t(C)              \tag{14}
$$
is constant. In particular
$$
      3t(C)=|C|-s+\sum_{j,a} w_{ja}.
$$
All constant-demand completions by full stars have demands
exactly $t(C)+dM$. Each such demand t costs $3t+s$.

Indeed the triangle sum of f is $|C|-s$. Choose a uniform
triangle through x. Each of its other two vertices, in random
order, is a uniform neighbor, since the number of completions
of an edge is constant by coordinate permutations. Thus with
the disjointness walk W,
$$
                 (1+2W)f=(|C|-s)\mathbf1.
$$
By the [walk computation](#the-full-classes), after subtracting
a constant only first-degree functions of exact coordinates
remain. Write their point coefficients as $a_{ji}$. Differences
within each coordinate are integral by exchanging two points
in one vertex. Take $w_{ji}=\max_l a_{jl}-a_{ji}$.
The same exchanges prove uniqueness up to a constant vector
in each coordinate, and the minimum fixes that constant.
Summing (14) on one triangle gives the formula for t.
Adding a common nonnegative integer in coordinate j increases
the demand by $db_j$ per unit. Conversely every omitted column
with empty omission set is a full star by triangle averaging
and the full-class theorem. This proves the assertions.

**Sharp test at four.** The prescribed graph exists for M if
and only if every cover (13) with $s=3$ satisfies
$$
           t(C)\equiv1\pmod4\quad\Longrightarrow\quad
                    (t(C)+3)/4\in M.                         \tag{15}
$$
For necessity a violation gives on P the actual lists (14)
at a gap and hence rules out every candidate graph. For
sufficiency the diagonal lower bound handles the members of M.
A saving at a gap descends to the first fold in its block.
Pad and trim to exact lists of size $4k-3$ on $12k-6$ names.
Every triangle misses exactly three names. Remove the full
stars, leaving (13). By reconstruction $4k-3=t(C)+4m$
with $m\in M$. Thus (15) would put k in M. This also handles
a single isolated gap. The same proof tests the gap part in
rank d with $s=d-1$, $t(C)\equiv1\bmod d$ and block
$(t(C)+d-1)/d$.

### What splitting a cover would and would not prove

Suppose C is a union of covers $C_i$ of positive multiplicities
$s_i$ summing to three. Let $w^i$ be their normalized corrections.
Equations (14) give the exact subtraction
$$
 t(C)=\sum_i t(C_i)-4\sum_j b_j
                     \min_a\sum_i w^i_{ja}.                  \tag{16}
$$
At rank four the diagonal price implies that the least nonnegative
residue $r_i$ of $-t(C_i)$ modulo four is at most $s_i$.
Indeed at positive demand t the diagonal costs $3t+r_i$,
and zero demand is immediate. If $t(C)\equiv1\bmod4$, the
$r_i$ sum to three modulo four, hence sum to three and each
equals $s_i$. Thus **every piece is itself tight on the
diagonal**. There can be no saving by splitting off a piece
with slack.

In particular if all the smaller blocks $(t(C_i)+s_i)/4$
belong to M, a split counterexample can occur only at a
multiple of the gcd. For an arbitrary gap, the same conclusion
of impossibility follows if in addition each exact coordinate
has some point simultaneously minimizing all corrections.
Otherwise the subtraction in (16) can matter. For instance
$3+3-2=4$ in the arithmetic of $\langle 2,3\rangle$ stays
inside, but $3+3-4=2$ in $\langle 3,4\rangle$ leaves it.
These are arithmetic illustrations only.

Splitting is itself a precise combinatorial problem. Construct
a hypergraph on the individual column copies, with one edge of
size three per triangle listing the missed copies. A proper
positive split exists exactly when some subset of copies meets
each edge **once**. Three unit pieces require a coloring of
the copies with all three colors present on every edge.
There is no general reason to assume such a coloring.

### An unsplittable cover on the actual product

In fact the obstruction to splitting already lives on a single
exact coordinate at a perfectly legal block. Fix a generator b,
write $r=4b$, and order its $3r$ points. Use the first $3r-6$
as names. If an r-set contains $a\le3$ of the six final points,
keep its earliest $r-3$ names. If $a>3$, keep all its names
and add the latest $a-3$ missing names.

This is proper. If one set adds h names, a disjoint set uses at
most $3-h$ final points and drops at least h of its latest names.
All its original names are missing from the first set, so every
added name it could meet is dropped. Both sets cannot add.
Pull back this coloring to P.

Partition the first $3r-12$ points into three fixed groups of
size $r-4$. Complete each group by one part of a partition of
the last twelve points into fours. In every other factor fix an
ordered triangle. Each vertex keeps its fixed group and takes
**one** of the six remaining names. Number those names 1 through
6. The rule is to take the first of 1 through 5 present, or 6
if none is present. In particular if the four points all lie
among the six final points, the latest missing name is 6.

Every pair $2\le i<j\le6$ occurs together with 1. Put all
points of 1 through 5 except i and j in the first part, i in
the second, and j in the third if $j<6$. Fill with the seven
other points of the twelve. Thus the missed triples include
**every triple on five names**. An indicator summing to one on
each such triple would have equal entries on the five names by
comparing triples with two places fixed, which is impossible.
Removing full stars changes none of the missed triples.

This example also gives a useful propagation test. Whenever two
missed triples share two names, a putative unit piece must assign
the same indicator to their two remaining names. Take the
equivalence relation generated by these equalities over **all**
frames. A triple identified to one class certifies indivisibility.
The example shows why indivisibility alone cannot certify a gap.

## Research brainstorm after triangle reconstruction

The following is a research plan. The formulas and examples
marked as deductions are proved here. The proposed rigidity
statements remain open.

### First separate a congruence from an inequality

**Deduction.** There is a way to test the arithmetic of (13)
using linear readings on individual columns. Choose a reference
point $c_j$ in each exact coordinate. For every point a there
fix a vertex containing a but not $c_j$ in that coordinate
(when $a\ne c_j$) and let $\Delta_{ja} f$ be the value after
replacing a by $c_j$ minus the value before. Put
$\Delta_{jc_j} f=0$. Fix a vertex x. Define
$$
 L_c(f)=f(x)+\sum_j\sum_{a\in x_j}\Delta_{ja} f .
$$
All the choices of evaluation vertices are made **before**
choosing the cover. On an exact cover, (14) gives
$$
 L_c(f)=t(C)-4\sum_j b_j w_{jc_j},\qquad
 t(C)=\max_c L_c(f).                                          \tag{17}
$$
Thus one reference tuple suffices modulo $4g$. Even though
$L_c(1_I)$ can depend on the chosen exchanges, its sum is
independent of them. This gives a concrete first conjecture
at multiplicity three,
$$
 \sum_{I\in C} L_c(1_I)\equiv1\pmod4
 \quad\Longrightarrow\quad
 \sum_{I\in C} L_c(1_I)\equiv-3\pmod{4g}.                      \tag{18}
$$
By (15) and (17) this is exactly the part of the problem outside
the multiples of the gcd. In particular for $M=a\mathbb N$
it is the whole problem. By the prime-power reduction it would
suffice to prove (18) on prime-power products to settle all
persistent gap failures.

What would still be missing? Let $q=\min M_{>0}$ and for each
attained residue u modulo q put $A_u=\min(M\cap(u+q\mathbb Z))$.
Assuming (18) and $t(C)\equiv1\bmod4$, put
$u=(t(C)+3)/4\bmod q$. This residue is attained since the
residues of M form the subgroup generated by g. Exactly the
following inequality is required:
$$
                 \max_c L_c(f)\ge4A_u-3.                     \tag{19}
$$
Indeed membership in M in this residue starts at $A_u$ and
continues by adding q. A single good choice of c suffices
once u is known. In particular it is worth seeking a selection
rule for the reference points using the whole cover. Averaging
the points or choosing different points for different columns
changes the question. For $M=\langle3,4\rangle$ and block 2,
the gcd test says nothing and $A_2=8$. This is the size of the
jump a proof of (19) must explain in that residue.

### What kind of proof might see the integer three?

**Proposed route 1.** Work on triples of *actual omitted names*.
For each triangle T, write $D(T)$ for its three omitted copies.
Use the configurations $(T,D(T))$ as variables, including the
underlying independent set for each copy. If a copy is chosen
at one triangle it has to occur at every triangle in its
omission set and nowhere else. This is an exact consistency
condition. One can try to prove (18) by summing identities on
two or three overlapping triangles, retaining these configurations
until after the comparison. A natural experimental target is
$a=2$, where a bad sum would be 1 modulo 8 instead of 5.
A certificate only in the unrestricted linear span of the
triangle equations is too optimistic, as the next calculation
shows.

**Deduction.** If signed columns are allowed, three empty
columns have demand zero. For any vertex v let $J_v$ denote
its singleton column. The sum of all $J_v$ has omission
multiplicity $|V(P)|-3$ and constant demand one. Subtract
$|V(P)|-6$ empty columns. The result has multiplicity three,
constant demand one, and zero corrections. This formally
violates (18) whenever $g>1$. All singleton columns here are
nonfull. Thus a group computation forgetting positivity cannot
recover even the first gap. Nor can positivity over the rationals
alone settle it. Indeed when $g>1$ the product has the extra-point factor
$KG(13,4)$. Put weight $1/4$ on each of its thirteen point
stars and $11/4$ on the empty column. Each triangle misses
exactly one of the thirteen stars. Thus (13) has multiplicity
three and f is identically one **with all corrections zero**.
Even integrality of the recovered demand and all correction
vectors fails to repair this fractional example. The integrality
that matters here is that of the nonfull columns themselves.

**Proposed route 2.** Use a stronger local comparison than the
size of one box union. For any rectangle of vertices $x_{ij}$
with triangles $(x_{ij},y_i,z_j)$, let $R_i$ be all names
appearing in row i of the x lists and $S_j$ those appearing
in column j. Then
$$
          (R_i\cap S_j)\setminus F(x_{ij})
                         \subseteq D(x_{ij},y_i,z_j).         \tag{20}
$$
Here F denotes the exact completed lists. Indeed a row hit
excludes the name at $y_i$, and a column hit excludes it at
$z_j$. Such rectangles arise by exchanging disjoint groups
of x points with y and z independently. Pool the left sides
over every rectangle through the **same ordered triangle**,
and over all reorderings, before counting to three. Four
distinct witnesses in this pool refute the coloring. A natural
inverse problem is to classify families for which these unions
have size at most three everywhere. Partial stars and the
indivisible example must survive any valid classification.
A two-by-two rectangle also gives the signed identity
$\Delta_i\Delta_j1_{F(x_{ij})}=-\Delta_i\Delta_j1_{D(T_{ij})}$
coordinatewise in the names. The y and z terms cancel. Thus
the mixed difference has support at most twelve, independently
of the demand. It would be useful to know when many such sparse
differences must use the same small set of names.

**Proposed route 3.** Try to disprove the conjecture first on
the smallest cyclic product. For $2\mathbb N$, an ordinary
coloring of $KG(23,8)\times KG(13,4)$ seeing at most five
names per 16 by 9 box would already suffice. Arbitrarily many
names are allowed. A search can therefore use equivalence
relations on vertices. Adjacent pairs must be inequivalent,
and every six vertices inside a box must contain an equivalent
pair. With transitivity these are necessary and sufficient for
this ordinary test. They avoid any guess about palette size.
A negative result for this search would still leave higher
local demands. A positive result gives a graph obstruction
by the explicit padding construction above. In particular,
testing only a projection onto the second coordinate risks
discarding the very freedom which could produce a counterexample.

## A single passing edge forces parity

Jason Gray and Nick Etz, with OpenAI mathematical assistance. 28 December 2026.

**Theorem.** If all exact indices are even, **one** passing edge
of (2) on any diagonal of a cheap gap coloring forces k even.
No odd cycle is required.

Apply simultaneous exchange to its two rows $+,-$. Their three
synchronized exterior columns $X,Y,Z$ have common portions
$P_X,P_Y,P_Z$ partitioning R into k-sets. Each row needs at
least k names of R at every exterior vertex.

Suppress the extra-point coordinates as follows. Keeping the three
exact parts fixed, swap one entry with a spare. The other two
columns force the same portion on the new column at both rows.
These swaps generate all permutations. Hence columns whose exact
parts avoid Z take their portions in $P_X\cup P_Y$. Complementary
exact parts in $X\cup Y$ at opposite rows therefore receive
complementary k-sets whenever their extra parts are disjoint.
The portions are independent of the extras since any one-point
change admits a common disjoint partner in those coordinates.
The same holds for each block pair.

Halve each block simultaneously in every exact coordinate.
Write $f_\pm(X_iY_j)$ for the k-sets on these mixtures,
$i,j\in\{0,1\}$ and $\bar i=1-i$. We have
$$
 f_-(X_{\bar i}Y_{\bar j})=(P_X\cup P_Y)\setminus f_+(X_iY_j).
$$
For $c\in P_X$ compare $X_iY_j$ in the positive row with
$X_{\bar i}Z_{\bar l}$ in the negative row. Disjointness implies
that membership in $f_+(X_iY_j)$ forces membership in
$f_+(X_iZ_l)$. Interchanging Y and Z gives the converse.
The $P_X$ part thus depends only on $X_i$. The six resulting
sizes add to k in every pair from different blocks. Taking
one half from each of three blocks forces all sizes to be $k/2$.

For $M=2\mathbb N$, a cover in (18) whose reconstructed coloring
has one passing edge therefore satisfies $t(C)\equiv5\bmod8$.
Excluding edge-free failures remains necessary.

For just two exterior rows parity is sharp in this abstract
sense. In one exact coordinate of any index b and for even k,
split each $P_X$ into equal halves. In the positive row make
the first half available whenever the column meets X, the
second only when it equals X. Reverse these rules in the
negative row. Do this for all three blocks. Every column has
at least k available names and disjoint columns in opposite
rows have disjoint available sets. Trim to k. The anchor is
synchronized even if b does not divide k. This example makes
no assertion about extension to P.

## Opposite colors survive freezing every large coordinate

Assume the eight-name case at a least gap. In (11) write
$U=X\times Y$, where $Y=KG(13,4)$ and X contains all the other
factors with the special points deleted. Every factor $KG(n,r)$
in X satisfies $n-2r\ge6$, since in an exact factor $r\ge8$
and we deleted at most two points. Keep any proper choice of
one name at each site of U. Each shore of a complete bipartite
subgraph in U sees at most five colors. Indeed choose any
opposite vertex and replace one entry in the hole coordinate
by z. This still avoids the entire shore, so (11) applies.

**Fixed-coordinate theorem.** Let A,B be any two nonempty
cross-adjacent sets in X. For every ordered pair of distinct
names a,b and every alternating Gale placement of Y on $S^5$,
some normal makes **all** entries on A times the positive
hemisphere have color a and all entries on B times the negative
hemisphere have color b. Here a hemisphere of Y consists of
all four-sets in its open ground hemisphere.

For the proof use the alternating placements from the first-gap
argument, now on $S^6$ for the X factors. One may retain just
$2r+6$ points of each. At a normal put a probability on the
r-sets of its positive hemisphere by normalizing the products
of positive parts of the readings on those sets. This varies
continuously, with full support on the indicated sets. Use the
same rule on the negative side, and take products. For Y use
all thirteen points on $S^5$.

Initially feed X the equatorial inclusion of the Y normal.
Contract this inclusion to a constant through $S^6$, always
using opposite X hemispheres on the two sides. At the endpoint
concentrate the two X distributions continuously on a single
edge of their supports. By point permutations in each factor
we may prescribe this edge in advance to lie in $A\times B$.
Finally interpolate to the uniform distributions on A,B.
Throughout, the Y distributions are unchanged functions of the
normal and the two product supports are cross-adjacent.

Push the two probability measures to the palette and subtract.
Normalize to unit length in the zero-sum space of dimension
seven. We get a homotopy of maps $S^5\to S^6$, initially odd.
Every image has at most five positive and at most five negative
entries. Choose u with zero at a, $-6$ at b and one elsewhere.
Project orthogonally off u in the zero-sum space and normalize.
This is defined throughout, since both directions of u are
forbidden. The resulting maps $S^5\to S^5$ have odd degree
by the odd mapping theorem and homotopy invariance. Hence the
final map hits the projected and normalized direction of
$e_a-e_b$. Before projection this requires a positive multiple
of
$$
                         e_a-e_b+\lambda u.
$$
A nonzero $\lambda$ gives six entries of the same strict sign.
Thus $\lambda=0$. The two palette distributions have disjoint
supports, proving the claim.

In particular every fixed X row uses all eight names. Much more
is forced. Define
$$
 K_a(x)=\{J\in Y:\text{every entry on }N_X(x)\times\{J\}
                              \text{ has color }a\}.
$$
For each $b\ne a$ some $J\in K_a(x)$ is disjoint from a
$J'$ of color b at x. Whenever x and y are joined by a walk of
length three the families $K_a(x),K_a(y)$ are cross-intersecting:
use the middle edge. For $KG(23,8)$ any two distinct vertices
have such a walk. Their complements each have size fifteen
and their union has size at least sixteen, so disjoint eight-sets
can be chosen from them. This argument does not assert that
$K_a(x)$ is internally intersecting.

## Nine distinct colors across a complete bipartite graph

Here is an obstruction for the **unbounded** palette in the
ordinary local test. Let
$$
          U=\prod KG(3r+\eta,r),\qquad \eta\in\{-1,1\}
$$
with the parameters varying by coordinate, $r\ge2$. Test boxes
of side $2r$ for the minus sign and $2r+1$ for the plus sign.
Suppose every box sees at most five colors in a proper coloring.
Then **the two shores of any complete bipartite graph together
see at most eight colors**.

Indeed each shore fits into a box, by taking complements of
one opposite vertex. If the conclusion fails we can take
five colors on a first shore and at least four on the second.
In each coordinate extend the two disjoint ground unions to
a partition A,B of the whole ground, writing $a=|A|$, $b=|B|$.
Each part has size at least r. Both corresponding product
grounds still fit boxes and their palettes are disjoint.

Consider mixed vertices E with e points in A and $r-e$ in B
in each coordinate. For a minus coordinate take $e=a-r$,
except when $a=r$ allow either zero or one. For a plus
coordinate take $e=\max(0,a-r-1)$. Each such vertex fits
with the whole A ground in a box. Consequently its color is
one of the five A colors. Any two mixed vertices fitting
together with B in a box have the **same** color since B
already sees at least four other colors.

These comparisons connect the mixed vertices. Change one A
point at a time with e fixed, allowing arbitrary changes in
the B parts. The size used together with B is at most $b+e+1$
in the changing coordinate, within the box limit whenever
$e>0$ in the ordinary fixed-size cases. In the exceptional
minus case pass through zero to change the singleton, using
at most $b+1=2r$. Other coordinates use just $b+e$.
Thus all mixed vertices have one color.

But two can be disjoint. In each ordinary coordinate
$2e\le a$ and $2(r-e)\le b$, directly from the formulas
(with $a\ge r+1$ in the ordinary minus case). In the exceptional
case choose zero and one, filling B by $r$ and $r-1$ distinct
entries. This contradicts properness.

### Why a counterexample needs the small factor

If all factors have $n-2r\ge7$, such a coloring is impossible.
Indeed on $S^7$ use alternating placements of $2r+7$ points
and the two continuous color distributions of the preceding
proof. Their difference is odd, has coordinate sum zero,
is never zero and has support at most eight. Take a linear
map to $\mathbb R^7$ sending the palette basis vectors to
points on a moment curve in general affine position. It
cannot annihilate this difference by affine independence
on every set of at most eight. This contradicts Borsuk–Ulam.

Thus for **every** $X_b$ in the palette-free ordinary test,
a solution depending only on the coordinates other than
$KG(13,4)$ is impossible. More generally fix any nine-set T
in that small factor. At some vertex x of the other factors
the row on the four-sets of T has **no color of frequency at
least one half**. Otherwise choose one such color at each x.
For adjacent x and y the two families of occurrences of a
common chosen color would be cross-intersecting in $KG(9,4)$.
Two families each of size at least half cannot be so: the
regular disjointness walk gives neighborhood size at least
the family size, with equality for a nonempty family only
for the whole space, since two-step walks connect the graph
(single exchanges have a common disjoint partner).
Thus the choices give a proper coloring of the other product.
Every box there still sees at most five colors by adjoining T,
which we just excluded.

## The cost of an anchored edge in arbitrary indices

Return to a passing edge with interior rows A,B and exterior
blocks X,Y,Z. Write C for the remaining interior row, so A,B,C
partition the interior. Write $\beta$ for the vector of s exact
indices. The edge defines a nondecreasing integral function
$$
 d:[0,\beta]\cap\mathbb Z^s\to[0,k],
 \quad d(0)=0,\quad d(a)+d(\beta-a)=k,\quad
 d(a+a')\le d(a)+d(a')                                      \tag{21}
$$
whenever the arguments are in the box.

Use the parity proof without halving. For subsets U of X of
size vector a and V of Y of size vector $\beta-a$, the positive
$P_X$ part on $U\cup V$ depends only on U. Compare to the
negative column $(X\setminus U)\cup(Z\setminus W)$ where W
is any subset of Z of size $\beta-a$, then reverse the
comparison. Denote the result by $p_X(U)$. The sizes of
$p_X(U)$ and $p_Y(V)$ sum to k, so depend only on sizes of
the inputs. Comparing all three block pairs gives the same d
for all blocks. The negative portion in $P_X$ is
$P_X\setminus p_X(X\setminus U)$, also of size $d(a)$.
Inclusion $U\subseteq U'$ gives $p_X(U)\subseteq p_X(U')$
by comparing with a negative column using $X\setminus U'$
and the rest in Z.

In a three-block mixture with X part U, the positive $P_X$
portion is contained in $p_X(U)$. Take an opposite negative
column with $X\setminus U$ and a subset of Y of size a
avoiding the mixture. This is possible coordinatewise.
Apply this to all three parts and add. Since at least k
names are needed, $d(a)+d(a')+d(\beta-a-a')\ge k$, proving (21).

### A required excess of common points

The private parts $J_A,J_B$ in (7) are disjoint by comparing
different anchor columns, and have size $3k-3$. Put
$J_C=D\setminus(J_A\cup J_B)$, of size $3k$. Every such name
has a witness in $B\cup C$ and one in $A\cup C$ by (6) and (7).

Fix a subset U of the exact points of C of size vector
$a\le\beta$. At least $d(a)$ names in $J_C$ have **every**
witness in $B\cup C$ meeting U. Replace a subset V of X of
size a by U in the vertex $A\cup X$. Its list still avoids
$J_B$ by comparison with $B\cup Y$. It avoids $P_Y,P_Z$ by
comparison with $B\cup Y,B\cup Z$. In $P_X$ it also avoids
the $d(a)$ names used by the negative column with V and the
remaining entries chosen in Y, using disjoint extra parts.
With at most $3k-3$ names from $J_A$, it needs at least
$d(a)$ from $J_C$. Their original witnesses in $B\cup C$
must all meet U. Interchange the rows using the equal sizes
of their portions to get the same conclusion on $A\cup C$.

For each name in $J_C$ intersect all its witnesses in $B\cup C$
and count the exact points of C in this intersection. Summing
over the names and applying the singleton case gives at least
$$
             3\sum_j b_j d(e_j)\ \ge\ 3k+3                    \tag{22}
$$
at a gap, and likewise for the other side. Here $e_j$ is the
unit vector. Subadditivity gives the weak bound with $3k$,
and equality would place k in M. Thus at least one name on
**each** side has two common C points. The two names need
not agree. If h names have empty such intersection, the total
of the multiplicities beyond the first is at least $h+3$.

## The third row bounds every failure of additivity

Suppose now $M=b\mathbb N$ with its single exact generator,
and assume a passing edge at a gap. The two exterior rows
alone allow much freedom. The third interior row C imposes
the following further requirements:
$$
 0\le d(u)+d(v)-d(u+v)\le1\qquad (u+v\le b).                 \tag{23}
$$
Moreover $d(i)$ is always a rounding of $ik/b$, and equals
$ik/b$ at integral arguments. Here and below variables in
the box are integers.

For $S\subseteq X$ define
$$
 E_X(S)=|p_X(S)\cap p_X(X\setminus S)|.
$$
This is the loss in taking the intersection of the positive
and negative X portions on S. For every proper nonzero
size there exists an S of that size with $E_X(S)\ge1$.
Indeed the b singleton sets $p_X(\{x\})$ have total size
$bd(1)>k$ by (21) and the gap. Separate two points sharing
a name and use monotonicity. The same holds in Y and Z.

Let $u+v+w=b$, with u,v positive. In C take any set U of w
exact points. For each $U'\subseteq U$ replace any $|U'|$
points of Z by $U'$ at **either** of the two rows A,B.
Keep the original extra parts. Let $L_Z(U)$ be the union
of the $J_C$ names in all these lists. The argument of (22)
gives $|L_Z(U)|\ge d(w)$ already for a single replacement
with $U'=U$.

Choose $S\subseteq X$ of size $b-u$ and $T\subseteq Y$ of
size $b-v$. Form the vertex with exact part
$(C\setminus U)\cup S\cup T$ and extra parts those of
$C\cup X$. This vertex avoids all the replacement vertices,
so cannot use $L_Z(U)$. It also avoids both original Z
columns, excluding $J_A,J_B,P_Z$. Its $P_X$ names must lie
in the intersection of the two X portions on S. To see this,
compare to both rows on the column using $X\setminus S$ and
$b-u$ points of Z with extra parts from Z. The complementary
column rule proves the assertion. Likewise for T. Counting
the available names at this vertex gives
$$
 4k-3\le 3k-|L_Z(U)|+d(b-u)-E_X(S)+d(b-v)-E_Y(T).
$$
Equivalently,
$$
 (|L_Z(U)|-d(w))+E_X(S)+E_Y(T)
             +[d(u)+d(v)+d(w)-k]\le3.                         \tag{24}
$$
The same calculation works with any permutation of the three
exterior blocks. Each summand is nonnegative. Choose S and T
independently to separate repeated singleton names. This gives
(23), including the trivial zero cases by $d(0)=0$.

For the rounding assertion put $D(i)=d(i)-ik/b$ and extend
periodically. For sums below b the error
$D(i)+D(j)-D(i+j)$ lies in $[0,1]$, at b it is zero, and
above b it lies in $[-1,0]$ by reflection. Average over
$j=0,\ldots,b-1$. The left side averages to $D(i)$, and
the zero term at $j=0$ forces $|D(i)|<1$. This proves the
claim.

**Equality propagates.** If $d(u)+d(v)+d(w)=k+1$, all three
sizes are positive. Then every $E_X$ at any of these sizes
or their complements is at most one. For every U as above,
$|L_Z(U)|=d(w)$. Every full replacement of w entries by U
on either row uses exactly this same $J_C$ set, independent
of the entries removed. Even the partial replacements have
their $J_C$ names inside it. With S,T separating repeated
names the third vertex must use every available name in the
count, including the whole of $J_C\setminus L_Z(U)$.

Such equality is unavoidable for **some triple with $w=1$**.
Indeed $bd(1)>k$ and telescoping the increments of d gives a
positive defect for adding one. Thus for each fixed exterior
block Z, replacing any one of its exact entries by c in C
costs precisely the same $d(1)=\lceil k/b\rceil$ names in
$J_C$ on both rows, for every choice of the removed entry.
Across the $3b$ choices of c there must be repetitions. If
one name repeats for c and c' in this block, it cannot occur
on **any** singleton replacement in either other block:
compare opposite rows, choosing c or c' different from the
incoming point. This last exclusion uses the actual two-row
agreement. Within a single block two replacements usually
intersect in the retained entries, so disjointness of their
palettes does not follow.

## One passing edge suffices for every cyclic monoid

**Theorem.** For $M=b\mathbb N$ and its canonical product, a
cheap coloring at a gap admits **no edge** of (2) in any frame.

The new step is to use saturation of the third row twice at
the same vertex, with different choices of the block left out.

### Common names at a positive defect

Suppose $u,v,w>0$, $u+v+w=b$ and
$d(u)+d(v)+d(w)=k+1$. For $U\subseteq C$ of size w (here and
below using the exact coordinate), we claim
$$
             |L_Y(U)\cap L_Z(U)|\ge d(w)-1.                   \tag{25}
$$
Take an exact subset I of Y of size u separating two singleton
positions sharing a name in $P_Y$, and likewise J of Z of size v.
Consider the vertex with exact part $A\cup U\cup I\cup J$,
with extra parts from $A\cup Y$. It avoids the B row on X,
so excludes $J_B$ and $P_X$. It uses at most $d(u)$ names of
$P_Y$ by comparison with the B column using $Y\setminus I$
and u entries of X, with extra parts from X. Similarly it uses
at most $d(v)$ of $P_Z$. Thus it uses at least
$k-d(u)-d(v)=d(w)-1$ names of $J_C$.

Choose $S\subset X$ of size $b-v$ separating a repeated
singleton pair. Use the third vertex of (24) with exact part
$(C\setminus U)\cup S\cup(Y\setminus I)$ and extra parts
from $C\cup X$. It is disjoint from the vertex just constructed
and, by equality in (24), uses all of $J_C\setminus L_Z(U)$.
Repeat with $Z\setminus J$ and a separating subset of X of
size $b-u$, keeping the same extra parts. This excludes all
of $J_C\setminus L_Y(U)$. Hence (25).

For disjoint U,V of this size we have
$L_Y(U)\cap L_Z(V)=\varnothing$. Indeed the full replacements
give the entire sets on either row, so choose opposite rows
and use the different retained blocks. In particular the
intersections in (25) are proper lists on $KG(3b,w)$.

### Subtracting the same point names at every size

Put $h=d(1)-1$, $r=k-bh$, so $1\le r<b$ by rounding and the
gap. The equality triple with $w=1$ gives h names $Q_c$ in
$L_Y(\{c\})\cap L_Z(\{c\})$ for each point c of C. These
sets are disjoint. Keep these choices fixed. The remaining
palette $J_C\setminus\bigcup_c Q_c$ has size $3r$.

For any equality triple, the intersection in (25) avoids
$Q_c$ whenever $c\notin U$, by the same opposite-row
comparison between a full w-replacement and a singleton
replacement in different blocks. Thus after deleting all the
$Q_c$ the intersections still give lists of size at least
$g(w)-1$, where $g(i)=d(i)-hi$.

The function g starts at zero, ends at r, has $g(1)=1$,
and its successive increments are zeros and ones by (23).
They form a palindrome by reflection. If $r\ge3$ let w
be the first position with $g(w)=2$. Then $2\le w\le b-2$,
since $g(b-2)=r-g(2)$ when $g(2)=1$, and otherwise $w=2$
and $b\ge4$.

There is an equality triple with this w. If $w>2$, then
$g(w+1)\le g(w-1)+g(2)=2$, so take $u=1,v=b-w-1$.
If $w=2$, some consecutive pair of increments sums to less
than two since $r<b$. It cannot be the first or last pair.
By (23) its sum is one, so writing it as
$g(u+2)-g(u)$ gives the desired triple.

Consequently $KG(3b,w)$ has an ordinary coloring on $3r$
names. But the Kneser lower bound gives
$$
                     3b-2w+2>3r.
$$
Indeed for $w=2$ use $b-r\ge1$. For $w>2$ the zero
increments in positions 2 through $w-1$ and their reflections
are disjoint since the second one-increment precedes or
equals the penultimate one-increment when $r\ge3$.
Thus $b-r\ge2(w-2)$, more than enough. The same alternating
hemisphere proof as above gives the Kneser lower bound.

### The last two residues

For each exterior block the $3b$ singleton replacement lists
of size $h+1$ on $J_C$ must repeat some name at different
points, since $3b(h+1)>3k$. As proved after (24), a repeated
name is confined to its block among all singleton replacements.
It therefore lies outside all the $Q_c$. Choose one such name
per block, giving three distinct residual names, each with
two specified distinct points of repetition.

For any b-set T in C, use the vertex $A\cup T$, taking its
extra additions inside the extra parts of C. By comparison
with the three B anchor columns it needs at least k names
from $J_C$. It cannot take $Q_c$ for $c\notin T$, by comparing
with the B singleton replacement at c. Thus it needs at
least r residual names. The same holds with B in place of A.
Each of the three chosen repeated names is forbidden unless T
contains **both** its specified points, again by comparing
with the opposite row.

Choose two random disjoint b-sets T,T' in C. For each specified
pair the chance of lying in either is
$2b(b-1)/(3b(3b-1))<2/9$. By a union bound there are disjoint
T,T' capturing none. Choose the extra additions in C disjoint
as well. The adjacent vertices $A\cup T,B\cup T'$ now require
$2r$ distinct residual names while at most $3r-3$ remain.
This is impossible for $r=1,2$, completing the proof.

This theorem concerns a passing **edge**. It does not prove
that every optimal restriction has one. In particular the
modular assertion (18) still requires ruling out cheap
colorings for which all frames are edge-free.

## From many indices to one family of minimal subsets

The key point for several indices is that a positive additivity
defect supplies its own separating names. We obtain a numerical
test for the existence of even one passing edge.

Use (21). For $u+v+w=\beta$ put
$\delta=d(u)+d(v)+d(w)-k$. For **every** S in X of size
vector u one has $E_X(S)\ge\delta$: in its complement take
a subset T of size v. Both $p_X(S)$ and $p_X(T)$ lie in
$p_X(S\cup T)$, so their intersection has size at least
$d(u)+d(v)-d(u+v)=\delta$. Use monotonicity once more.
The same works in every block and at every permutation of
the sizes. The construction of (24) works coordinatewise,
taking complements within the respective blocks. Hence
$3\delta\le3$. In particular
$$
          0\le d(u)+d(v)-d(u+v)\le1.
$$
At a positive defect, (24) saturates at **all** choices of
the indicated subsets. The argument of (25) now applies
word for word with vectors: choose I,J of sizes u,v and
the comparison subsets of X of sizes $\beta-v,\beta-u$.
All the E terms needed are one. Full replacements on either
row recover the same $L_Z(U)$ of size $d(w)$.

For each j put $h_j=\min_a(d(a+e_j)-d(a))$ over admissible
increments. This is either $d(e_j)$ or $d(e_j)-1$. Call
the latter indices active. Write
$$
 g(a)=d(a)-h\cdot a,\quad r=g(\beta),\qquad
 n=\sum_{j\ {\rm active}} b_j .
$$
Inactive coordinates do not affect g. In this section g denotes
the residual function, not a greatest common divisor. It has
increments zero or one, and every active coordinate has both
kinds of increments. On the n distinct active positions of
one exterior block regard g as a set function by taking the
vector of counts. It is nondecreasing and subadditive, its
value on a singleton is one and complementary values sum to r.
Since $k=h\cdot\beta+r$ is a gap, r is a positive gap too.
There must be active coordinates, and $r<n$.

For each active position c in C fix $h_j$ names $Q_c$ in
the intersection of its Y and Z singleton replacement lists,
using (25) at a defect for $e_j$. All are disjoint. Put
$H=\sum_{j\ {\rm inactive}}h_jb_j$. The remaining palette
has size $3(r+H)$. We keep H explicitly since the defect
argument does not supply singleton lists for inactive points.

### Minimal sets reaching two

Suppose $r\ge3$. On the $3n$ active points of C take the
hypergraph of all inclusion-minimal sets U with counts
$w\le\beta$ and $g(w)\ge2$. Then **the disjointness graph of
these sets is colorable with $3(r+H)$ colors**.

First we show each such w occurs in a positive defect triple.
Represent w by a set W in the n positions of an exterior block.
It has value two and every nonempty proper subset has value one.
If W participates in no positive defect, then for every subset
B outside W we have $g(W\cup B)=2+g(B)$. By splitting W into
two nonempty parts this forces $g(A\cup B)=g(A)+g(B)$
for every $A\subseteq W$. Thus g is additive across the cut.
If W has two points, g is cardinality on W, contradicting
activity there. Otherwise W has a positive defect internally
by taking a pair of singletons. There can be no positive
defect outside W, since the two defects would add to two.
So g is cardinality on the complement, which is nonempty by
$r\ge3$. This again contradicts activity. The set argument
uses that every position of an active type can be made to
exhibit the zero increment by permutation.

Now apply (25) to U. At least $h\cdot w+1$ common names occur.
Among the chosen point names only those on U can occur by
opposite-row comparison. At least one name remains. For any
two disjoint hyperedges, even of different size vectors, the
remaining lists are disjoint by comparing a full Y replacement
on one row to a full Z replacement on the other.

Here is an explicit numerical consequence. Compute
$$
 B=\max_{g(x),g(y)\le1}\ \sum_{j\ {\rm active}}
 \begin{cases}
  3b_j&\max(x_j,y_j)=b_j,\\
  x_j+y_j&\text{otherwise},
 \end{cases}                                                  \tag{26}
$$
where x,y range over the active box. Necessarily
$$
                       3n-B\le3(r+H).                         \tag{27}
$$
Indeed B is the largest number of active points retainable
in two disjoint sets neither containing a hyperedge. Truncate
the counts on each side at $b_j$. Below saturation their sum
is the actual count. At saturation give all remaining points
to a saturated side. Absence of a hyperedge is exactly the
condition that the truncated value is at most one.

For completeness the lower bound follows from the odd mapping
argument directly. Suppose the graph has m colors with
$B+m<3n$. Put the $3n$ points in linear general position on
$S^m$. For each color take the maximum over its hyperedges
of the minimum positive-part reading of the points in the
edge, using zero for an empty class. Subtract the corresponding
value at the antipode. Borsuk–Ulam gives a common zero. Both
readings for a color must vanish since opposite open hemispheres
give disjoint edges. Hence the two open hemispheres together
retain at most B points. At most m readings vanish by general
position, a contradiction.

In particular, if there is just one active index b and $H=0$,
(27) recovers the cyclic exclusion for $r\ge3$, even if there
are other factors. For $r=1,2$ and $H=0$ the repeated-name
argument also works with several active indices: the singleton
totals exceed $3k$ in each exterior block, and a random pair
of disjoint choices in C uses independent partitions by index.
A specified pair in different coordinates is captured with
probability $2/9$, still sufficient for the union bound.

### What is left by this test

The test is necessary. It is not an equivalence. One must first check the reflection identity, the
increment minima and the exact box constraints. In general a
large H weakens (27), and different coordinates can saturate
on different shores in (26). Even a complete exclusion of
passing edges at all gaps would still leave the existence
question for edges in the original colorings.

## The modular conclusion for an arbitrary anchored cover

**Corollary.** With $g=\gcd M$, (18) holds for any cover
whose reconstructed coloring has a passing edge on some
diagonal. In other words it suffices to prove the existence
of **one pair** in the twelve-letter test to obtain all the
congruences, with no condition on the number of generators.

Indeed if $g>1$, use the canonical product for $g\mathbb N$,
with one exact index g and extra indices below g. It maps to
the original product in a way which can be chosen to carry
a fixed labelled diagonal to **any prescribed labelled
diagonal**. In each exact index b take $b/g$ disjoint copies
of the source g-coordinate. At an extra index $i=qg+r$
take q such copies and one copy of the extra coordinate r
if $r>0$. At $r=0$ leave one unused point. These maps preserve
disjointness. Distribute the copies inside the twelve prescribed
target blocks, using the spare for the target spare when present.
The source blocks then map to the target blocks on every
four-set of labels. In particular the lists and all tests on
the diagonal survive unchanged. If g did not divide k this
would contradict the cyclic theorem. The case $g=1$ is immediate.

### A finite sufficient target for all the congruences

The [abstract incidence test](#a-finite-incidence-problem-independent-of-the-fold)
can now be run with **an edge instead of an odd cycle**.
For any fixed Z and two disjoint triples, rules 1–3 and
equality of their ordered labels imply a passing edge by (1)
and (2). Conversely the equality analysis of (2) gives (1)
on both ends and therefore those rules, by the same charge
argument. Thus proving that every permitted incidence datum
admits such a pair would prove (18) universally. Even an
edge-free *datum* would leave a separate extension question.
The same coloring of P would have to evade this pair on every
independent choice of the block partitions.

The remaining arithmetic obstruction after this modular target
is (19) at gaps divisible by g. The cyclic map cannot address
those, since its new block is then a member.

## Removing the inactive contribution exactly

Both H in (27) and the qualification $H=0$ for the small
residues can be removed. Put the inactive entries **inside**
C for replacements but **outside** C for the vertices testing
them.

Partition the inactive positions of C into $V_X,V_Y,V_Z$ of
the full inactive sizes $b_j$ each. Choose H names $D_X$
in $L_X(V_X)$ by the replacement argument of (22).
For every active point c,
$$
 D_X\subseteq L_X(V_X\cup\{c\})=:M_X(c).
$$
The enlarged size occurs in a positive defect triple.
The singleton does, and inactive entries can be redistributed
arbitrarily since they contribute linearly. Thus $M_X(c)$
has size $H+h_j+1$ for c of type j and occurs in full at
**either** row on any such full replacement. All inactive X
entries have then been removed. Hence $M_X(c)$ and $M_Y(c')$
are disjoint for $c\ne c'$ by opposite rows. In particular
the three reserves are disjoint and $M_X(c)$ avoids the
other two reserves.

Every $Q_c$ and every common list in (25) on active points
avoids all three reserves. Compare to a different block
among the two defining the common list, enlarging the reserve
by an active point outside the tested subset. Thus
$$
                              3n-B\le3r.                       \tag{28}
$$

For the small residues use $M_X(c)\setminus D_X$ in place of
the singleton lists. These have size $h_j+1$ in the common
palette of $3(k-H)$ remaining names. The modified Y and Z
lists still contain $Q_c$. For each block the total size
over all active c exceeds $3(k-H)$ since $n>r$. Choose a
repeated name per block. Each is confined to its own block
among these lists by the opposite-row comparison, so the
three are distinct and avoid all the $Q_c$.

Test with two vertices. The first uses A, a set of size
$b_j$ in each active C coordinate (collectively T), the
entire inactive X blocks, and extra additions in C. The
second uses B, disjoint active choices T', the inactive Y
blocks and disjoint extra additions in C. They are adjacent.
The first avoids $J_B,P_Y,P_Z$ and uses at most H names
in $P_X$: compare on the opposite row with the exterior
column consisting of the active X blocks and inactive Y
blocks with extra parts from Y. Its $P_X$ portion has size
$k-H$. Likewise for the second vertex. Each therefore needs
at least $k-H$ names from $J_C$.

The first vertex avoids **all** $M_i(c)$ for $c\notin T$
by opposite-row comparison, even for $i=X$, since no inactive
exterior point remains in the full replacement. This excludes
the whole reserve, all $Q_c$ off T and each selected repetition
unless T captures its pair. Likewise for T'. Choose T,T' as in
the random two-set argument. We again need $2r$ distinct names
among $3r-3$. Thus $r\ge3$ in every surviving case, and a
single active index is excluded regardless of inactive weights.

## At a passing edge the remaining gap is at most five

Assume the exact indices are distinct as in the canonical
product without duplicates. Among the active indices call j
high if $g(2e_j)=2$ and low otherwise. Let L be the sum of
the high indices. Then
$$
                       s=r-L\in\{1,2,3,4,5\}\setminus M.      \tag{29}
$$
Here s denotes a residual block, not a palette surplus.
This bounds the part remaining after subtraction of
$h\cdot\beta+L$. It does not assert a failure at the smaller
block s.

Indeed any pair of distinct high types i,j has
$g(e_i+e_j)=2$. Otherwise $g(2e_i+2e_j)\le2$ by pairing
across types and is at least three by pairing within types.
Thus every pair of high points is a minimal hyperedge.
Their graph requires at least $3L-2$ colors if $L>0$.
In particular $r\ge L$, with equality excluded by the gap.
The hyperedges supported entirely on low points have no
color in common with these high pairs. Their palette therefore
has size at most $3s+\epsilon$, with $\epsilon=2$ if $L>0$
and zero otherwise.

Apply the two-shore count (26) to the low points only, taking
maximizing truncated vectors x,y there. Let J consist of the
low indices where **neither** side is saturated, and for
$j\in J$ put
$$
 a_j=x_j+y_j,\qquad z_j=\left\lceil (b_j-a_j)_+/2\right\rceil .
$$
The hemisphere bound and subadditivity respectively give
$$
 \sum_{j\in J}(3b_j-a_j)\le3s+\epsilon,\qquad
 s\le 2+\sum_{j\in J}z_j .                                   \tag{30}
$$
For the latter, the high points contribute at most L.
Allocate each low coordinate first to x, then to y up to the
remaining capacity. Each contributes at most one in total
over all coordinates by monotonicity. Fill the remainder in
pairs and at most one singleton per type, at unit price per
part since the types are low. In particular
$$
       \sum_{j\in J}(3b_j-a_j-3z_j)\le 6+\epsilon .
$$

For clarity here is the full small check. For $0\le a\le2b-2$
the cost $3b-a-3\lceil(b-a)_+/2\rceil$ is at least
$\min((3b-3)/2,b+2)$ by separating $a\le b$ and $a>b$.
Thus only $2\le b\le6$ can occur. Enumerate distinct indices
with total cost at most eight and drop s in their generated
monoid. The following are all surviving possibilities for J,
writing its indices rather than their labels. These are
necessary conditions only.

| J | s with high points | s without high points |
|---|---|---|
| empty | 1, 2 | none |
| 2 | 1, 3 | 3 |
| 3 | 1, 2, 4 | 4 |
| 4 | 2, 3 | 3 |
| 5 | 2, 3, 4 | none |
| 6 | 2, 5 | none |
| 2, 4 | 3, 5 | none |

This finite calculation can be reproduced as follows.

~~~python
from itertools import combinations, product
for eps in (2, 0):
    for length in range(6):
        for J in combinations(range(2, 7), length):
            out = set()
            for row in product(*(range(2*b-1) for b in J)):
                low = sum(3*b-a for b,a in zip(J,row))
                high = 2+sum(max(0,b-a+1)//2 for b,a in zip(J,row))
                reach = {0}
                for s in range(1, high+1):
                    if any(s-b in reach for b in J):
                        reach.add(s)
                    elif low <= 3*s+eps and (eps or s >= 3):
                        out.add(s)
            if out:
                print(eps, J, sorted(out))
~~~

For a minimal generating set the last row is absent. In
particular if every generator is at least seven, high points
must occur and only the remainders one and two are possible.
The subtraction of L was a palette lower bound on a subgraph,
not the construction of coordinated star layers, so the earlier
small-residue proof for r cannot simply be repeated for s.

## One passing edge suffices for every monoid

Jason Gray and Nick Etz, with OpenAI mathematical assistance. 28 December 2026.

**Theorem.** In a cheap coloring at any gap of any admissible
monoid, no labelled diagonal admits even one passing edge
of (2). This includes the sporadic gaps divisible by the gcd.

This argument bypasses the high-index subtraction and the
small table. Use (21)–(25), the proof that minimal sets
reaching two occur in a positive defect triple, and the
inactive reserves. Recall $r=k-h\cdot\beta>0$. Use the palette
$$
 \mathcal R=J_C\setminus
     \left(\bigcup_i D_i\ \cup\ \bigcup_c Q_c\right),
               \qquad |\mathcal R|=3r .
$$
For each block i the lists $M_i(c)\cap\mathcal R$ are nonempty:
they have lost H reserve names and at most $h_j$ point names
at c of type j. Other point names are excluded by comparing
to a different block in the definition of $Q_{c'}$.
There are $3n>3r$ active points. In each block choose a name
$\lambda_i$ occurring at two distinct points. The three names
are distinct by opposite-row comparison.

**Separate all three pairs.** Partition the active points of C
by type into three equal parts $T,T',T''$, independently
and uniformly. Some partition makes none of the three specified
pairs monochromatic. The probability of monochromaticity is
$(b_j-1)/(3b_j-1)<1/3$ within one type and $1/3$ across
types. If all three bounds are equalities, the first two events
have positive intersection: put both pairs in T, possible
since each type occurs at most twice among their endpoints
and every exact index is at least two at a gap. The union
bound is then strict.

Use the two adjacent test vertices of the inactive argument
on T and T'. They each need at least r names of $\mathcal R$,
and neither can use any $\lambda_i$. This suffices for
$r=1,2$. For $r\ge3$ we recover **another $r-2$ distinct
forbidden names**, all on the same partition.

**Use the entire third part.** On the n points of $T''$ form
the hypergraph of all inclusion-minimal subsets U reaching
$g(U)=2$, with g evaluated on the count vector. No truncation
is needed since $T''$ has the active counts of one exterior
block. By (25) and the minimal-set argument,
$$
          W_U=L_Y(U)\cap L_Z(U)\cap\mathcal R\ne\varnothing .
$$
Indeed the intersection before deletion has size at least
$h\cdot w+1$ for the count vector w of U, avoids all reserves
and can use only the point names belonging to U. Disjoint
hyperedges have disjoint lists by opposite-row comparison.

For either $i=Y,Z$ we have $W_U\subseteq L_i(V_i\cup U)$
by inclusion of partial replacements. This larger set occurs
in full on either row since adding inactive counts preserves
the positive defect. The full replacement retains no inactive
exterior entry. Both test vertices therefore avoid $W_U$,
as U lies in $T''$. Furthermore each $\lambda_j$ occurs
in $M_j(c)$ at a point c **outside** $T''$. Choose $i\ne j$
among Y,Z and compare the full replacements on opposite
rows. Their active additions are disjoint, as are their
inactive additions and retained exterior blocks. Thus $W_U$
avoids all three $\lambda_j$.

Finally the disjointness graph on these hyperedges needs
at least $r-2$ colors. Two disjoint hyperedge-free subsets
P,Q of $T''$ have values at most one each, so
$$
 r=g(T'')\le g(P)+g(Q)+g(T''\setminus(P\cup Q))
             \le2+n-|P|-|Q|.
$$
Apply the two-hemisphere proof of (27) on n points.
Selecting one name from each $W_U$ thus excludes at least
$r-2$ names beyond the three repetitions. The two adjacent
vertices need $2r$ distinct names with at most
$3r-3-(r-2)=2r-1$ available. This contradiction proves the theorem.

This settles the arithmetic selection question under the
single-edge hypothesis, including (19). A single passing
pair for every twelve-letter center would now suffice for
the entire graph theorem. An abstract center without a pair
would still have to extend consistently over all product frames
to give a counterexample.

## An edge from a mirrored link

Call two disjoint triples A,B aligned when on the remaining
six letters i the lists have the form
$$
 F(A+i)=J_A\sqcup P_i,\qquad F(B+i)=J_B\sqcup P_i
$$
with all eight pieces disjoint and $|P_i|=k$,
$|J_A|=|J_B|=3k-3$. All twenty choices of Z among the six
give passing edges. The three complementary columns at B
alone give the opposite union for A and conversely.

**Link lemma.** For $m>0$ let every four-set on $m+6$ letters
have a nonempty list on m names, disjoint across disjoint
four-sets. There exist disjoint triples A,B such that the
lists on $A+i,B+i$ are identical singletons for each remaining
letter i, giving a bijection with the names.

Use the barycentric subdivision of the boundary of the
$(m+6)$-dimensional crosspolytope. A vertex is a nonempty
signed face $(S,T)$ of disjoint sets. If both have at most
three elements, label it by $\pm(|S|+|T|)$ with any antipodally
consistent sign. Otherwise select a shore of size at least
four, a four-set therein and a name c on it. Label by $6+c$
with that shore's sign, making antipodal choices. This gives
a simplicial odd map to the unsubdivided boundary: comparable
faces cannot receive opposite labels of equal magnitude.

The mod-two degree is one, so an odd number of maximal flags
map bijectively to the all-positive facet. The first six
faces in each such flag have lower labels and end with a core
$(A,B)$ of size three on each shore. Group flags by these
first six faces. For some fixed initial flag the remaining
count is odd. Its upper link is the subdivided crosspolytope
boundary on the remaining m letters, and this count is the
mod-two degree of the upper map on that sphere. For $m=1$
use reduced degree on the zero-sphere.

This upper map is homotopic to the simplicial map sending
$+i$ to any positive name on $A+i$ and $-i$ to any negative
name on $B+i$. Within each subdivided simplex all the labels
of both maps lie in a common face, since opposite signs use
disjoint four-sets on the two shores of the largest signed
face. Straight-line interpolation stays in the boundary.
Nonzero degree forces surjectivity. With just m positive
and m negative vertices, each sign gives a bijection. Equal
names across signs require the same i. The choices were
arbitrary, so both lists there are singletons.

**Consequence.** If one can charge at least $k-1$ distinct
names per letter simultaneously in any diagonal, that
diagonal has an aligned pair. Extend the charges to every
name with a common point. Then $h_i=k-s_i\in\{0,1\}$,
and there are $m+6$ unit letters for m residual names.
On four unit letters at least one residual name is required.
Apply the lemma there. For $m=0$ simply split the six unit
letters into two triples. On any remaining zero letter the
residual list of either extension is empty by comparison to
all opposite unit extensions. Every extension on either
side must now use all charges at its four letters by counting.
The private parts are the charges of the triples and each
shared part is the charges at i plus its residual singleton
if present. This proves alignment even with partial stars.

In particular a cheap gap coloring must fail the simultaneous
charge condition on every diagonal. The case of a deficiency
of two or more at a letter remains.

## One double deficiency

**Theorem.** A diagonal with $h_z=2$ and all other $h_i\le1$
has a passing edge.

Let p be the number of unit letters, called lights. If $p\le7$
there are four zero letters, so apply four deletions. Otherwise
$m=p-4\ge4$ names remain. Choose an ordinary residual name on
every light four-set and a pair $T_A$ of residual names on
$A+z$ for each light triple A, possible by the demands.

Use the signed crosspolytope on the **p lights only**. On the
barycentric subdivision use four lower labels (signed face
sizes through four, with antipodally consistent signs). On
larger faces with four or more lights on a shore use one of
the ordinary names with the corresponding sign. On a face
of sizes $(3,2)$ use a fixed positive name from the triple's
pair and reverse signs for $(2,3)$. At $(3,3)$ with triples
A,B one may choose a positive name of $T_A$ different from
the fixed name of $T_B$, or the reverse negative choice.
Make these choices antipodally. This is a simplicial odd map
to the sphere on $4+m=p$ labels. Ordinary labels can never
conflict with opposite names from earlier triples, by
disjointness of the underlying four-sets. The choice at
$(3,3)$ handles the only other possible upper conflict.

By grouping flags as in the link lemma, some lower core of
size four has a nonzero mod-two degree on its upper link.
For a core with four on one shore a fixed ordinary name
there cannot occur with opposite sign. For a $(3,1)$ core
the fixed name of the triple cannot occur negatively: the
only possible negative triple choice is at $(3,3)$ and
was chosen to avoid it. Likewise for reversed cores. Thus
a nonzero link has core $(2,2)$, say A,B, with m remaining
lights.

### What can change its degree?

On the upper link the only faces without ordinary labels
are the individual vertices and edges $(+i,-j)$ with
$i\ne j$. At $+i$ use the positive simplex on $T_{A+i}$,
and at $-j$ the negative simplex on $T_{B+j}$. On the edge
use any path between the chosen endpoints in the union of
target faces on these four signed vertices, with antipodal
pairs forbidden. This space is a cone if the unsigned pairs
differ (an exclusive vertex is a cone point) and the boundary
of a square if they coincide. Extend over every larger face,
and over the same-sign edges, by coning the boundary from
its fixed ordinary barycenter label. These cones are valid
since the label avoids all possible opposite labels of every
subface. The original upper map is one such choice.

Vertex choices can move continuously within their simplices:
prepend and append the endpoint paths on incident edges,
then extend by the same cones. With endpoints fixed the
only remaining freedom is winding around a square when
$T_{A+i}=T_{B+j}=D$. Changing one such edge path can change
the degree only if the ordinary map on its complementary
link has nonzero mod-two degree.

Indeed the part of the subdivided domain affected by this
change is the join of the edge with the order complex of its
strict cofaces. This latter complex is the subdivided sphere
on the remaining $m-2$ letters. The maps on the common
boundary agree. Gluing the two balls along it gives the join
of the closed path in the square with the strict-coface map.
All strict cofaces have ordinary labels outside D by comparison
with the opposite marked triple. Thus the target is the join
of the square and the sphere on the other names. The difference
in degrees modulo two is the degree on the glued sphere, the
product of the two degrees by the join formula (or by counting
preimages in the open join at a fixed intermediate parameter).

If this complementary map has nonzero degree we are done.
Its core is $A+i,B+j$. As in the link lemma we may replace it
by any choices on the remaining single extensions. Surjectivity
forces the same singleton bijection on both sides outside D.
On the z extensions we already have both names of D, and
no other is possible by the opposite singletons. On zero
extensions no residual name is possible. Counting now forces
all charges on every extension as before, giving alignment.

### A map missing one signed vertex

Assume therefore that all these complementary degrees vanish.
Then the original nonzero upper degree is invariant under all
the choices just described. Some name c occurs on at least
three positive pairs $T_{A+i}$. Otherwise every name occurs
exactly twice, since there are $2m$ incidences. For every
two remaining letters j,l an ordinary name on $B+j+l$ can
occur on the positive side only at j,l. This would require
$\binom m2$ distinct names, impossible for $m\ge4$.

In this **fixed link** choose negative
ordinary labels always on four-sets containing B. Likewise
choose positive ones containing A. This change is a homotopy:
on each simplex both sets of ordinary choices and the original
lower subface labels share a face by cross-disjointness. Now
each negative four-set uses just two further letters, so no
negative ordinary label can be c by its three positive occurrences.

Choose all negative vertices avoiding c. Each opposite edge
can be joined avoiding the negative c vertex: if its endpoints
have the same unsigned name, first move to the other positive
choice and then to the negative endpoint. Otherwise use the
direct edge. All cones still avoid the negative c vertex.
This gives degree zero, the required contradiction.

## Two of the three numerical inequalities hold together

In every exact twelve-letter center some disjoint triples A,B
and Z satisfy $|H_A|,|H_B|\ge6k-3$ simultaneously. In fact
if there is no passing edge there are at least **185** such
unordered row pairs counted with Z. What is missing in (2)
is the intersection of the two three-column unions.

Here is a small computational proof. For a name on p four-sets
let q be the number of six-grounds displaying it. Write $K_i(p)$
for the two-step lower shadow of the first p i-sets in colex.
By Kruskal–Katona on complements, $q\ge K_8(p)$. For a nonstar
use a point of maximum degree d and within its triples a point
of maximum degree j. Then
$$
 \lceil p/3\rceil\le d\le\min(p-1,130),\qquad
 \lceil3d/11\rceil\le j\le\min(45,d-\mathbf1_{d>30}).
$$
The first upper bound also uses Hilton–Milner. If all d sites
use the second point, a witness missing that point misses the
first too. At most $\binom{10}2-\binom62=30$ pairs complete
the two points while meeting the witness. Splitting first
according to the first point, then according to the second
among the sets through the first, gives
$$
 q\ge K_7(p-d)+\max\{K_8(d),K_8(j)+K_7(d-j)\}.
$$
These are just shadows on the remaining grounds after removing
the specified points. Only witnesses through the first point
are needed to lower-bound the contribution through that point.

The total of $165-p$ is 495. Sort p increasingly and omit
full stars, which contribute zero also to $462-q$. Equation
(4) bounds cumulative losses after one through five entries
by $138,260,369,450,495$. The following unbounded knapsack
calculation permits even unrealizable support sizes. Its state
is cumulative loss, number of nonstars and length capped at six.
The first option for each p allows an unrestricted support,
the second charges a nonstar with its improved estimate.

~~~python
from math import comb

def shadow(p, k):
    total = 0
    for i in range(k, 0, -1):
        if p == 0:
            break
        j = i
        while comb(j+1, i) <= p:
            j += 1
        if i >= 2:
            total += comb(j, i-2)
        p -= comb(j, i)
    return total

def nonstar(p):
    return max(shadow(p,8), min(
        shadow(p-d,7) + max(shadow(d,8), min(
            shadow(j,8)+shadow(d-j,7)
            for j in range((3*d+10)//11, min(45,d-int(d>30))+1)))
        for d in range((p+2)//3, min(131,p))))

limit = [0,138,260,369,450,495,495]
D = [dict() for _ in range(496)]
D[0][0,0] = 0
for p in range(27,165):
    for flag in range(1 + int(p<=131)):
        score = 462 - (nonstar(p) if flag else shadow(p,8))
        for loss in range(496-(165-p)):
            new = loss + 165-p
            for (m,l), value in D[loss].items():
                state = (m+flag,min(6,l+1))
                if new <= limit[state[1]]:
                    D[new][state] = max(D[new].get(state,-10**6), value+score)
print([max(v for (j,_),v in D[495].items() if j==m) for m in range(15)])
~~~

The resulting upper bounds for $\sum(462-q)$ at zero through
fourteen nonstars are
$$
918,897,877,844,812,770,696,630,540,478,373,283,210,105,19.
$$
With at most three nonstars the sum of the deficiencies is
at most nine, giving either four zero letters or only unit
and zero deficiencies. Both cases already give a passing
edge. Otherwise the total deficit of the 924 six-grounds
from $6k-3$ is at most 812, by double counting.

Call grounds at or above this threshold high. Close them under
complementation. Inside this closure the total deficit is
nonnegative by pairing complements, whose palettes are
disjoint. Outside, each ground costs at least one. Thus the
closure has size $l\ge112$. On six-grounds join pairs meeting
in three points. This regular graph of degree 400 has least
eigenvalue $-40$: on the successive differences of the spans
of containment indicators of j-sets the eigenvalues are
$$
 \sum_{i=0}^j(-1)^{j-i}\binom ji\binom{6-i}3
               \binom{6-j+i}3
      =400,0,-40,0,16,0,-20
$$
in order. Indeed an intersection of size i with the given
j-set gives the two binomial factors when counting neighbors
containing that set, and inclusion-exclusion gives the leading
coefficient. The internal edge count is at least
$l(440l/924-40)/2$ by separating the constant vector.
Flipping either endpoint to its complement preserves adjacency.
Hence at least one quarter as many edges have two high endpoints,
giving at least 185. Taking their intersection as C and the
complement of their union as Z yields the required rows.

## Two double deficiencies

**Theorem.** A diagonal with $h_z=h_w=2$ and all other
deficiencies at most one has a passing edge.

There are p unit letters, called lights. By four deletions
we may suppose $p\ge7$. There are $m=p-2$ residual names.
On a set S of lights put $D(S)$ equal to the union of the
residual lists on four-sets inside $S\cup\{z,w\}$. In particular
$D(S)$ has size at least three for a pair S. For disjoint light
triples S,T the union $D(S)\cup D(T)$ has at least four names:
compare $S+z$ and $T+w$.

### Carriers and the two possible changes of degree

Use the signed crosspolytope on p lights with just two lower
labels. On signed faces $(S,T)$ of total size at least three
use the carrier consisting of all faces on $+D(S),-D(T)$
which contain no opposite pair. These complexes increase
under inclusion. When the palettes differ this is a cone
(an exclusive signed vertex is a cone point). When equal
of size q it is the sphere on q labels of dimension $q-1$.

Here are the extension details. Work on the subdivision by
chains. For each upper face of size l extend the map from
the complex of its proper upper subfaces to the cone from
its barycenter. The latter has dimension $l-3$.
If either shore has four lights use an ordinary name on four
lights therein as cone point, with the appropriate sign. It
has no opposite in the carrier. Otherwise both shores have
size at most three. Equal palettes are possible only at
$(2,2),(3,2),(2,3),(3,3)$, with respective lower bounds
$3,3,3,4$ on q. In all cases $q-1\ge l-3$, sufficient to
extend. Make the choices in opposite pairs. Join this upper
map with the signed lower-size labels on the initial parts
of chains. This gives an odd map on the sphere of dimension
$p-1$. Thus some core of size two has upper map of odd
degree on its link of dimension $m-1$. For continuous choices
the same flag count applies by simplicial approximation on
the upper complexes, or by taking a regular value inside
the join of a lower edge and an upper facet and counting
modulo two over lower flags.

Fix this core. Each upper cell in its link is now the simplex
of the added signed letters. Its dimension is $l-3$. We can
choose carried maps on these cells without antipodal constraints.
We claim that **in the absence of a passing edge** every such
choice gives the same degree modulo two.

Indeed when comparing maps, extend a homotopy by increasing
cell dimension. The only possible obstructions are equal
palettes D of size three at $(3,2)$ or $(2,3)$ and of size
four at $(3,3)$, where the carrier sphere dimension equals
the cell dimension. At these cells one can change a filling
relative to its boundary. As in the preceding section, the
degree change modulo two is the product of the glued filling
degree and the degree of the complementary link, provided
the cofaces are coned from labels outside D. We detail this
point to account for simultaneous changes of several cells.

For a single such cell all strict cofaces have contractible
carriers. In the $(3,2)$ case, say S is the triple, T the
pair, a nonordinary strict coface must have form $(S,T+i)$.
There is a negative name outside D there by the four-name
bound. It is a cone point. In the reversed case reverse
signs. Ordinary cofaces always have cone points outside D.
Consequently one may first recone all strict cofaces of this
cell, by homotopy fixed elsewhere, in increasing dimension.
The coned extension on the affected ball is the join with
the map on chains of strict cofaces. Replacing the filling
and reconing gives the product formula. This operation leaves
all other potentially obstructing cells unchanged. Equivalently
one may first extend the boundary homotopy to the cell by
the homotopy extension property for a simplex, then compare
its endpoint with the desired filling. All prescribed motions
on smaller cells extend to higher cells with free endpoints
by that same property. This justifies treating the changes one
cell at a time.

Suppose the complementary degree is nonzero. For $(3,3)$,
write S,T for the triples. On the $m-4$ remaining lights the
ordinary extensions give the same singleton bijection outside
D on both sides, by the link lemma's interpolation argument.
On $S+z,S+w,T+z,T+w$ the residual lists have size exactly
two by comparing opposite different marks inside the four
names of D. Every zero-letter extension on either side
avoids all residual names by comparison with the opposite
D and the opposite light extensions. Thus all charges are
present on all these single extensions. Use any three outside
letters other than the two marks as Z in (2), possible since
there are four such letters. Each gives k shared names. Off
S the opposite ground contains T, both marks, and the fourth
outside letter. Its union contains all four names of D by
definition, all the charges there by the single extensions,
and the singleton on the fourth letter if light. This gives
$6k-3$ names (the three unit letters of T and the two marks
have deficiency sum seven). Likewise off T. This is a passing
edge even if the two marked columns fail to agree.

At $(3,2)$ there are $m-3$ remaining lights. Positive single
extensions on $S+i$ use only names outside D by comparison to
$T+z+w$. Negative extensions at $T+i$ in the complementary
link use a name outside D from one of $T+i+z,T+i+w$.
The singleton interpolation still works. At a larger signed
face, opposed choices involving a positive ordinary set are
disjoint, and a negative ordinary label also avoids every
opposite positive ordinary set. Thus nonzero degree gives
the same bijection outside D. In particular the entire residual
list on $S+i$ is its singleton, and on $T+i+z$ the only possible
outside name is that same singleton, by comparison to all
$S+j$ for $j\ne i$. In D it must avoid the at least two names
of $S+w$. Since it needs two names, it takes the singleton
and the unique remaining name d of D. In particular $S+w$
has exactly two names. The list on $T+z+w$ has all three.

The triples S and $T+z$ are now aligned. The shared part at
w consists of the charges there and the two names of $S+w$.
The private residual name at $T+z$ is d. At a zero-letter
extension of S all residual names are forbidden by the
opposite lists. At a zero-letter extension of $T+z$ only d
is possible and one residual name is required. All counts
force all charges on the indicated extensions. This proves
alignment, with signs reversed if necessary. It proves the
degree-invariance claim.

### Omitting a signed vertex

For a core of type $(2,0)$ fix a name c in its palette. In
all upper carriers remove the negative c vertex. The positive
c vertex remains a cone point everywhere. The reversed case
is identical. Thus these cores have degree zero under the
no-edge assumption.

The remaining core has one positive light a and one negative
light b. Among the m sets $D(\{a,i\})$ on the remaining lights
some c occurs at least four times. Otherwise all names occur
exactly three times. For each triple of remaining letters an
ordinary name on that triple with b can occur only at these
three indices. This would require $\binom m3$ names, impossible
for $m\ge5$.

Delete negative c in every carrier of this link. Ordinary
positive cone points are still available when S has four
lights. For T of size at least four use b with three other
lights: a fourth occurrence of c opposite forces this
ordinary choice to avoid c. For smaller shores write
$P=D(S)$ and $N=D(T)\setminus\{c\}$. If unequal the carrier
is still a cone. At equality with both shores of size at
least two we have $|P|\ge3$. The only possible failure to
fill a cell is at $(3,3)$ with $|P|=3$.

Here is a coherent choice that fills these last cells as
well. In the link such a cell is a tetrahedron with two
positive and two negative vertices. The positive palette
on both positive vertices and their edge is the very same
three-set P, by inclusion and the lower bound three. Arrange
that its boundary map factors through identification of the
two positive vertices. Explicitly choose vertex images by
a fixed rule on their signed palettes. On positive edges
whose endpoint and edge palettes coincide use the constant
map. On opposite edges use a fixed path depending only on
the ordered endpoint palettes (the carrier is determined
by these since the core is fixed). On a triangle with two
positive vertices having the same palette as their positive
edge, collapse them to one and use the opposite edge path.
On triangles with one positive vertex and two negatives
choose a filling depending only on the positive palette
and the ordered negative face with its subfaces, keeping
the same order on the negative vertices. Such fillings
exist by the dimension check above. All other faces of
dimension at most two can be filled by that check or an
ordinary cone. These prescriptions are compatible on
shared faces. On the exceptional tetrahedron use the
already chosen one-positive triangle map after merging the
two positive barycentric coordinates. This extends its
boundary in the required carrier. All larger cells have an
ordinary cone.

We have constructed a carried map omitting negative c. Its
degree is zero, contradicting the odd degree and invariance.
This proves the theorem.

### Redistribution of the two marks

The proof also gives the case of one deficiency three and
all others at most one. After four deletions are excluded,
choose a unit letter w and treat the exceptional letter z
and w as the two marks of weights three and one. In fact
put $a=h_z$, $b=h_w$, with $a+b=4$, $a,b\ge1$.

The carrier bounds are unchanged. A light pair with the two
marks needs three residual names and opposite triples with
different marks need $a+b$ names between them. At $(3,3)$
with equal palettes of size four the single marked extensions
therefore use exactly a and b names respectively and have
all charges. The opposite ground count is unchanged.

At $(3,2)$ with equal palettes D of size three, $T+i+z$
needs a names and avoids the b or more names on $S+w$ in D.
It must therefore use a name outside D. This gives the
negative link choice directly. With nonzero complementary
degree the only available outside name is the matching light
singleton, so $S+w$ has exactly b names and $T+i+z$ uses
that singleton and all $3-b=a-1$ other names of D.
They form the fixed private residual part at $T+z$.
A zero-letter extension there requires and can use just
these $a-1$ names. The alignment and degree contradiction
follow as before.

Thus on every diagonal of a hypothetical gap failure, every
complete assignment of the star-supported names satisfies
$$
                   \sum_i(h_i-1)_+\ge3.                       \tag{31}
$$
If a letter of deficiency three is the only heavy letter,
there are enough unit letters to designate w since otherwise
four zero letters are available. In particular (31) forces
at least six nonstars since at least nine letters are positive
and $\sum h_i=m+6$.

## No eight-name failure survives

**Corollary.** In the product normalization (9) any cheap
gap coloring leaves at least **nine** uncharged names.
No minimality in the gap is required. Consequently the
eight-name scenarios studied earlier are excluded.

Suppose $m\le8$ in (9). Then $\ell=1$, $p\le1$ and
$q=m-6+p$. Choose a diagonal. Each charged product name
is charged on the diagonal to the label of its point,
since every name is used there by scalar optimality.
Before any additional charges the deficiency at label i is
$$
                 h_i^{\,0}=1+q(i)-p(i),
$$
where the two weights are summed over its labelled blocks.
If $p=1$ and $q>0$, place the excess and any positive hole
under the same label. Even in one coordinate this is possible
because exact indices are at least two. The sum of positive
parts above one is now at most two, also immediate if $p=0$
or $q=0$. Completing the assignment can only decrease it.
This contradicts (31). In particular (11) with eight names
has no solution on the actual product at such a gap. This
does not decide the relaxed two-factor box tests.

At nine names the same choice of diagonal gives exactly
three units above one. No residual name can be supported
through any label of initial deficiency above one on such
a diagonal, since assigning it there would give the same
contradiction. This condition holds for **every** choice
of the partitions satisfying the placement rule.

There is also a sharper count in the twelve-letter problem.
In an edge-free center at least six nonstars are needed by
(31), so the shadow calculation bounds the total deficit by
696. Thus $l\ge228$ and the number of simultaneous high
pairs is at least
$\lceil228(440\cdot228/924-40)/8\rceil=1955$.
All of them must miss the last inequality of (2).

## A single deficiency four

**Theorem (with finite checks).** If $h_z=4$ and every other
deficiency is at most one, the diagonal admits a passing edge.

There are $8\le p\le11$ lights after the four-deletion case
and $m=p-2$ residual names. Here the carrier must retain
names which might be used on a marked extension, even if
they have not been used there. For a light set S of size
at least two define $D(S)$ to be the residual names **absent
from every ordinary four-set on the complementary lights**.
For smaller S put $D(S)=\varnothing$. This is increasing.
Every ordinary name on a four-set in S belongs to $D(S)$
and is exclusive against the opposite carrier. For a triple
A the residual list on $A+z$ shows $|D(A)|\ge4$.

### Two finite bounds

First $|D(S)|\ge2$ on every light pair. Otherwise put
$t=|D(S)|\le1$ and $n=p-2=m$. There are $n-t$ names on
the n remaining lights. Intersect the ordinary sites of each
such name to obtain its kernel of size d. Each letter is in
at least $4-t$ kernels by the bound for a triple extending S.
Thus the sum of d is at least $n(4-t)$. But the total capacity
is less than $\binom n4$ for all such sequences, by the
first loop of [four_link.py](four_link.py). A kernel of size d
allows at most $\binom{n-d}{4-d}$ sites, with the Erdős–Ko–Rado
bound $\binom{n-1}3$ used for $d=0,n\ge8$.

Second, fix two different lights a,b. There is a name c such
that **no ordinary site through b avoiding a** uses c.
To prove this suppose every name appears there. Restrict to
the $n=p-1$ lights off a. All $n-1$ names occur through b.
Off each single letter at least two names are absent, by the
pair bound with a. Off each pair at least four are absent, by
the triple bound with a. The second check in the script
excludes exactly this combination for $n=7,8,9,10$.

In detail, use a Boolean for each site and name. Require at
least one name per site, forbid common names on disjoint sites
and require each name somewhere through letter zero (b).
An absence bit for a subset and name is equivalent to the
conjunction of the negations of the site bits disjoint from
the subset. Apply the two lower bounds to these bits. No
singleton-list assumption is made, and even a name used on
only one site is allowed. Sort the singleton absence matrix
lexicographically down the rows other than row zero and across
all columns, in descending order. This is valid by taking a
lexicographically greatest row-major matrix under the two
permutation groups. The auxiliary bits in the comparison
allow a violation only after a strict earlier inequality.
Running `python four_link.py` with python-sat and CaDiCaL 1.9.5
gave UNSAT in all four cases (667, 1248, 2171, 3577 variables
respectively). These are solver checks, not formal proofs
in a proof assistant.

### The extra critical cells

Use the two-lower-label construction of the two-double proof
with the new carriers. For two nonempty equal palettes the
bounds at $(2,2),(3,2),(2,3),(3,3)$ are now $2,4,4,4$,
so the extensions still exist. The only critical cells are
$(3,3)$ with four common names and $(2,2)$ with two.

At $(3,3)$ with equal four-set D the actual marked extensions
on both sides take all four names of D. The complementary
link argument of the two-double proof gives alignment if
its degree is nonzero: the remaining light singletons are
bijective outside D and zero extensions use no residual
names. Thus changes at such cells preserve degree in the
absence of alignment.

Consider a critical $(2,2)$ cell with pairs A,B and common
palette D of size two. Its strict cofaces have a complementary
link on $m-2=p-4$ lights. We describe an extension on that
link using names outside D. At a positive vertex i choose
a pair in $D(A+i)\setminus D$ and at a negative vertex j
one in $D(B+j)\setminus D$. Use the edge paths and ordinary
cones of the one-double proof, choosing ordinary four-sets
containing the appropriate core pair. These ordinary names
avoid D by its definition on the opposite pair. Moreover an
ordinary positive name avoids every permissible opposite
pair name on a subface, by the complementary-ground definition.
This map therefore satisfies the carrier conditions. It can
be joined to the filling of the critical edge. To see the
compatibility on boundaries, use the subdivision into chains:
on chains of strict cofaces prescribe this link map and on
chains meeting the edge take the join with its map. This prescription
can be completed on all other simplices. Keep the maps on
original cells not containing the critical edge, and fill
remaining simplices inside each strict coface successively
by dimension. Its carrier is contractible or, at a critical
tetrahedron, a three-sphere, which allows all extensions
through dimension three. There is no conflict on the fixed
subcomplex: the closed subdivided star meets the faces not
containing the edge only at its endpoints. Changing the
old completion to this one with fixed edge does not change
degree: the only higher critical moves are the already
treated tetrahedra. Now gluing two edge fillings with this
same complementary map gives the join degree formula.

That complementary map has degree zero in the absence of
alignment. Indeed apply the argument of the one-double
section to the chosen pairs on its $m-2\ge4$ letters. It
uses only the opposite avoidance of ordinary names and the
pair sizes. A winding obstruction can contribute only when
the two chosen pairs coincide and the smaller ordinary link
has nonzero degree. In that case the ordinary singletons
outside the four names (D and this pair) are bijective in
both directions. The two corresponding light triples have
their actual z lists inside the four names by the opposite
singletons, hence use all four, giving alignment. Otherwise
the omission of one signed vertex proves degree zero as
before. This proves invariance at the critical edges too.

Finally take a lower core of type $(2,0)$ or $(0,2)$ and
use a fixed name of its pair palette with that sign throughout.
For a core $(1,1)$ write a,b for its positive and negative
lights. Delete negative c from the carriers using the second
finite bound. Ordinary negative cones can always be chosen
through b, avoiding c. At equal reduced palettes the size
is still at least two at $(2,2)$ and at least four whenever
a triple occurs and the positive side has size three.
At $(2,3)$ equality gives at least three. These bounds
suffice for every extension. This constructs a degree-zero
map on each core, contradicting odd degree as before.

## A single deficiency five with at least ten lights

Suppose $h_z=5$, all other deficiencies are zero or one
and $p\in\{10,11\}$ letters have deficiency one. There is
a passing edge. We give the extra details since the case of
ten lights arises when one cannot fit the excess point in
the block containing two holes.

Now $m=p-1$. Use the same complementary palettes, this time
also for singleton S. On triples their sizes are at least five.
On a pair S the size is at least three. Indeed for $n=p-2$
and $t=|D(S)|\le2$ the $n+1-t$ kernels off S have total size
at least $n(5-t)$. For $t=0$ this exceeds their capacity,
for $t=1$ each kernel must have size four and the sites are
not covered, and for $t=2$ this is exactly the $n-1$ kernel
check of the preceding section.

Every singleton has a nonempty palette. Otherwise, off this
letter there are $n=p-1$ kernels on n lights of total size
at least $3n$ by the pair bound. Remove one point for each
singleton kernel, using additional arbitrary deletions if
necessary to remove exactly their number. No such name now
appears. The other classes have insufficient capacity on the
remaining ground. The following checks both orders, using
Erdős–Ko–Rado for an empty kernel whenever applicable.

~~~python
from itertools import combinations_with_replacement
from math import comb
for n in (9, 10):
    for ds in combinations_with_replacement(range(5), n):
        if sum(ds) < 3*n:
            continue
        m = n - ds.count(1)
        assert sum(comb(m-d, 4-d) if d or m < 8 else comb(m-1, 3)
                   for d in ds if d != 1) < comb(m, 4)
~~~

Use one lower label. At total size l the cells have dimension
$l-2$. The only possible equal-palette critical cells are
$(1,1),(2,2),(3,3)$ with sizes one, three, five respectively.
All other equalities give enough connectivity for homotopies,
since a pair gives at least three names and a triple five.
At $(3,3)$ the five names are forced on the two marked
extensions, so nonzero complementary degree gives alignment
as before. At $(2,2)$ removing the common three names leaves
pairs available on the triple extensions and the same
one-double link argument as above. Changing either kind
of filling therefore preserves degree without alignment.

At $(1,1)$ write a,b for the lights and c for the single
common name. The complementary link has $p-2$ letters and
$p-2$ names after removing c. On its strict cofaces the
pair and triple palettes after removal have size at least
two and four respectively. Ordinary choices through a or b
avoid c. To construct its map omitting one negative vertex,
use the second finite check of the deficiency-four proof:
on the $p-1$ lights off a the remaining $p-2$ names satisfy
the absence bounds two and four by subtraction of c. Some
remaining name never occurs through b there. Thus the same
dimension check after deleting its negative vertex gives
a complementary map of degree zero. Join it with either
choice at the critical vertex, completing remaining simplices
as in the critical-edge proof. All higher critical changes
were already treated. This proves invariance also for these
vertex choices.

Each lower core consists of one signed light. A constant name
from its singleton palette with that sign is carried throughout
its link. This contradicts the required nonzero degree and
finishes the proof.

## Nine uncharged names can survive only at index two

At a least failing gap for the fixed product, suppose $m=9$
in (9). Then necessarily $2\in M$, and precisely the following
two charge patterns are left by the preceding results.
The excess is a single unit in the index-two coordinate.

| k | nonzero hole weights, all in that coordinate |
|---|---|
| 3 | $1,1,1,1$ |
| 5 | $2,1,1$ |

Indeed $\ell=1$, $q=3+p$ and $p\le1$. By (10) the sum of
the truncated distinct-hole counts is at most two. If every
coordinate has at most $b_j$ distinct holes, we can place
all holes under a single label. Include the excess there
if possible. The initial deficiencies are then a four and
eleven ones, or, if the excess must stay out, a five, a zero
and ten ones. No additional charge is needed to perform the
preceding degree proofs: on four-sets of lights the residual
lists are nonempty, and on a triple of lights with the heavy
letter the required number of names is present. No empty
common-intersection hypothesis on the remaining supports
was used there. Both cases give a passing edge.

Consequently some coordinate needs more than its block size
in distinct holes. In (10) it must have index two and contain
the excess, since otherwise the truncation still counts at
least three. Its contribution uses the entire allowance of
two, leaving no holes elsewhere. The weight sum is four,
giving the table's two partitions. By least failure every
positive baseline has a point with zero charge, so the only
positive baseline is at index two and equals the largest
hole weight. This gives the stated k. In particular when
$2\notin M$ every least failure leaves at least ten names.
The table is necessary only; neither row supplies a coloring.
