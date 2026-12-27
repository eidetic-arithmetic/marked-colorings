# Stahl at five and the problem of common realization

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

*Research handoff, 26 December 2026 · [Proof index](README.md) · [Working guide](HANDOFF.md) · [Wider program](../README.md)*

**Subsequent results on 26 December.** The [joint center selection](Distinct-Leaf-Centers.md#result)
and [missing-facet proof](Three-Pencils.md#theorem) exclude six units
at sixteen. Only five units remain there. The [ten-point test](Five-Lift.md#theorem)
removes the first two rows in the overlap table below. Across orders
16–25 [all deficient four-sets have a four- or five-extension choice](Upper-25-Deficient.md#theorem).
For a general method see [the exterior rank estimate](Upper-25-Exterior.md#the-rank-bound).
The essay below records the frontier before these results.

[Wild bets for a breakthrough](#wild-bets-for-a-breakthrough) starts
from the two surviving unit cases. The [technical companion](Star-Quotient.md)
proves the reductions used there. The conjectural steps are in this essay.

## What would finish Stahl at five

For the Kneser graph on the five-subsets of an $n$-set, the remaining
claim is
$$
                 \chi_{5q-4}(KG(n,5))=qn-8 .
$$
Here $n\ge10$ and $q\ge1$, and $\chi_b$ is the least palette size
for assigning $b$ names to each vertex with disjoint lists at
adjacent vertices. The [joint reduction](five.md#theorems) leaves the following
**sufficient tests**.

| $n$ | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sufficient fold $b$ | 6 | 11 | 11 | 11 | 11 | 11 | 11 | 11 | 11 | 11 |
| Required $\chi_b$ | 24 | 43 | 46 | 49 | 52 | 55 | 58 | 61 | 64 | 67 |

All ten are open in this reduction. Through fifteen
[all folds hold](unpaid-fifteen.md#theorem). At every order the
other four residues hold. A saving propagates upwards in $q$ by
adding natural layers. In a least failing order one can get down
to $q\le3$, and [at sixteen to $q=2$](Lower-Units.md#theorem). The
exclusions at [26](Upper-26.md#statement-and-notation),
[27](Upper-Layers.md#result-and-hypotheses) and above use smaller
orders. They do not give unconditional prices above the gap.

Strip stars from a least failure. Enlarge the remaining classes to
maximal intersecting families. With $e$ the residual point weights,
$W=\sum e_i$, we must rule out $n-9+W$ families supplying
$1+e(S)$ different names on every five-set $S$. Minimize mass as
well as order. There are [at least five marks](four-marks.md#theorem),
[at most ten units of mass](mass-ten.md#theorem), at most
[one double](one-double.md#theorem), and [mass at most nine with
a double](double-ten.md#result). At sixteen the independent
[trace audit](trace-audit/Trace-Audit.tex) and the
[last 26 units of room](Lower-Mass-Eight.md#the-last-budget)
leave mass five, six or seven. The subsequent [joint projections](Lower-Units.md#exhaustion)
exclude both double profiles. The [three-column argument](Lower-Seven.md#theorem)
then excludes seven. Only **five or six unit marks** remain.
Completing them to all sixteen points by stars gives a six-fold
coloring with 23 names. That is why the first entry in the table is 24.

There is [no marked Hilton–Milner center](Lower-Six-Block.md#theorem).
At six units at least [three marked assignments have four common
leaves](Lower-Six-Columns.md#theorem). At least nine of thirteen
names occur on one-mark sites, and at most four are common to all
six marked facets. A proof requiring six common names would now
assume away the entire remaining six-unit case. These are facts
about **maximal** classes. When switching to exact row sums, retain
the containing maximal class for each trimmed name.

My first choice for the next proof is to work on **all the
deficient four-sets at once**. My second is to force **one incidence
table across every deletion**. The first starts where there are too
few colors to hide a mistake. The second starts where there are too
many restrictions for independent optimal choices to agree. I would
try to make them meet before producing another long sequence of
order-specific calculations.

## What the price proofs got right and where they lose the object

A repeated color has an identity. If it escapes a charge on one
layer by meeting an exceptional site, that same site can prevent its
escape on another layer. The real variable is the set of sites on
which that color can occur together. A degree, a number of leaves
or a total number of lost payments is a projection of this variable.

Three examples already in the proofs are worth keeping in sight.

1. A repeated pure site on six unit marks forces
   [four actual common names](Facet-Overlap.md#the-entire-four-mark-layer-is-forced).
   Six separate estimates on list sizes would allow those names to
   change with the omitted mark.
2. Even all the scalar positive-part comparisons leave a
   [simultaneous deletion obstruction](Shared-Crossings.md#a-compatibility-obstruction-lost-in-every-scalar-test).
   At one unit, two disjoint pairs of colors doubly hitting two
   ordinary points would erase four colors on deleting just three
   points. Both pairs can look economical in isolation.
3. The original greedy triangle selection at sixteen could destroy
   one trace and leave its pair cutting another live triple. The
   [repair](Opposite-Repairs.md#matching-before-payment) chooses a
   matching on the triples first, orients every flexible triangle
   from the matching, and only then pays for centers. This reverses
   the order of two existential choices. It changes the theorem
   one can prove with the same numerical tables.

The improvement at 27 was to keep one ordinary graph's degree tails
across all marks and pairs. At 26 it was to keep
[its triangle count](Upper-26.md#the-triangle-count-shared-by-all-restrictions)
in every induced count and charge the [change in a class's payment
when its edges disappear](Upper-26.md#the-cost-of-exposed-endpoints).
The 3,014 and 4,880 strictly positive price rows respectively close
these steps. They also diagnose the weakness of the method. Even
fixing the degree sequence and triangle count leaves freedom to put
the same exceptional color at different vertices in different tests.
An optimizer surviving the next price search should be asked to
**exhibit its common colors** before its numerical slack is taken
seriously.

## Sixteen as a problem of choosing representatives

For a four-set $X$ let $c(X)$ count the families all of whose members
meet $X$. These are the transversal records. At sixteen
[$c(X)\ge e(X)$](Lower-Cores.md#theorem), and
[at least 126](Lower-Deficient.md#theorem) have equality. Such an $X$
is deficient. Adding one name at every deficient set would supply
the entire four-set demand. The number of families is three below
the four-set price. Hence after making each resulting four-family
intersecting one must have lost at least
[126 individual payments](Multiple-Loss.md#theorem).

For each deficient $X$ make a list $L_X$ of the original names with
four or five extensions $X+y$. There is
[a five or at least two fours](Lower-Options.md#theorem).
For each name $F$, make a graph containing both its candidates
and its transversal records, with edges between disjoint four-sets.
A candidate disjoint from a transversal can extend only through the
four points of the transversal. This rules out five extensions.
It leaves open exactly the four-extension case in which the
extension set equals the transversal. Include those edges. If a
calculation insists on keeping every transversal, it must discard
each candidate adjacent to one.

There are two distinct ways to exploit multiple options.

* **Choose first.** Select one name per deficient set, then minimize
  vertex-cover cost in every color. Every selection costs at least
  126 in total. A single selection costing at most 125 ends the
  proof. One can already protect any one specified class from all
  four-extension assignments. This is the move that closed mass eight.
  Seek a simultaneous protection theorem for two or more classes.
  The first thing to isolate is a trace whose entire list lies in
  the classes one wants to protect. Also check conflicts between the other
  choices and compulsory transversal records.
* **Delete first.** Keep all options, and first consider covers that
  spare the transversals. Every deficient $X$ left uncovered after
  deletion costs all $|L_X|$ removals. At least 126 such $X$ must
  remain. If $u$ of those have just one option the cost is at least
  $252-u$. A bound below 252 alone is inconclusive when single
  options survive. If transversal deletions are allowed, count their
  actual loss separately, including compensation by spare options.
  This distinction matters most at the small number of very flexible
  classes.

For the five-extension vertices the [nine-point block
proof](Lower-Nine.md#active-four-sets) is unusually strong. Disjoint
$X,Y$ with the same name have unique missing members $Y+i,X+i$,
with the **same** $i$. Each connected component with an edge thus
lives on a single nine-set. The [permutation
bound](Lower-Nine.md#permutation-bound) costs at most 70 deletions,
35 with a transversal pair and 15 with two. Near equality should
force the nine-point blocks themselves. The unused information is
that a large block forbids many extensions in *other* colors through
the demand at its opposite sites. A promising stability problem is
to classify two near-extremal blocks that can both be active in a
saving. Keep the identity of the extra point $i$ in every such comparison,
even when several points have equal degrees.

Here is an exact way to find the next obstruction. Give each
candidate occurrence a retention bit. Forbid both ends of each
disjointness edge and count actual shortfalls at the four-sets.
Ask for at most 125 losses. In a local calculation keep separate
copies of an occurrence and equate them whenever two restrictions
see the same decision. On inconsistency extract a small set of
equalities responsible. This is the [finite joint-choices
theorem](../../../proof-discovery/Joint-Choices.md#the-finite-theorem).
Every feasible repair must break a member of each such set. The
interesting output is a *family of unavoidable overlaps* that can
be priced on the original sixteen points. Applying this to one
imagined roster proves something about that roster only. A proof
has to cover all permitted rosters or derive a symbolic rule from
the obstruction.

## The local obstruction worth understanding

Fix a deficient $X$ at sixteen and put $Y=V\setminus X$. A nonempty
restriction to $Y$ has a core, the intersection of all its members.
Write $m$ for the number with core size at least two, $z$ for the
number with empty core, and $s_y$ for the singleton counts.
The [incidence assignment](Lower-Active.md#assigning-just-the-necessary-incidences)
retains just $a_y=1+e_y-s_y$ occurrences of $y$ among the larger
cores when these entries are nonnegative. Put $P=\{y:a_y>0\}$,
$p=|P|$. Distinguish a double **entry** $a_y=2$ from a double
**mark** $e_y=2$.

If no five-extension repair is available, then $m=3$. In a first
failure the following table describes all remaining **trimmed** rows.
Each digit gives a row size. An original four can trim to a three.

| Rows | $z$ | $p$ | Positive entries above one |
|---|---:|---:|---|
| 344 | 3 | 10 | One double |
| 444 | 4 | 10 | One triple or two doubles |
| 444 | 4 | 11 | One double |

The [disjoint-row proof](Lower-High.md#theorem) removes the cases
$p=11,z=3$ and $p=12,z=4$. Its idea should travel. Every forbidden
row gets a sign on the faces that can still see it. Both signs
are available together only when *both* sides avoid the row and
each has size at most five minus its size. The extra symbol pays
for itself by the time both signs are needed. At the remaining
faces, [the first varying column](Lower-High.md#three-comparison-symbols)
detects a genuine change of palette. Checking the four-sets alone
misses the [shorter witnesses](Lower-High.md#recovering-shorter-traces).

A five-extension repair is only part of a solution. Even if the
table were empty there would still be conflicts inside the nine-point
blocks. With $m=2$ the [support](Lower-Two-Eight.md#theorem) and
[negative-entry](Lower-Negative.md#disjoint-cores) arguments leave
nine or ten positive points. A proof eliminating every two-core case
would still have to treat five-extensions with more cores.

### The first failed parity identity

Set $\mu(T)=\sum_{y\in T}(a_y-1)$ on $P$. At $p=10$ call a five-set
$S\subset P$ regular if neither it nor its complement contains a
trimmed row. Let $Z(S)$ be its actual palette among the $z$ empty-core
families. The two opposite sites require at least $1+\mu(S)$ and
$1+\mu(P\setminus S)$ such colors. These add to $z$. Hence
$$
 |Z(S)|=1+\mu(S),\qquad Z(P\setminus S)=[z]\setminus Z(S).
$$
Every singleton family centered on the site must serve there. This
is an unusually small place to study common realization exactly.

Write $\mu_i=a_i-1$ for $i\in P$.
For disjoint fours $A,B$ in $P$ with unused set $I$, try partitioning the
$z$ colors into $C_A,C_B,(C_i)_{i\in I}$ of sizes
$\mu(A),\mu(B),(1+\mu_i)_{i\in I}$. Ask for the actual palettes
at $A+i,B+i$ to be $C_A\cup C_i,C_B\cup C_i$ respectively.
This is the weighted counterpart of a
[rainbow pair](rainbow-pairs.md#completing-a-partial-pair).
The elementary rule that a partial pair has zero or two completions
breaks immediately.

Take $z=3$ with the unique double entry in a triple $D$, an opposite
four $B$, and three unused points $i,j,k$. Suppose the six sites
in the complementary comparisons are regular. Give $B+i,B+j,B+k$
distinct singleton colors $1,2,3$ and give the complementary sites
the complementary pairs. All the disjointness comparisons among
these six sites hold. **All three choices** of the point appended
to $D$ work. For example at $D+i$ use $C_{D+i}=\{1\}$, $C_B$
empty and singleton parts $\{2\},\{3\}$ at $j,k$. This example
concerns one link. Extending it to a saving is a separate question.

The defect itself supplies information. The intersection of the
three palettes on the extensions of $D$ is empty even though
$\mu(D)=1$. At a mixed site with trace $D$, every empty-core color
is excluded by one of the opposite sites. If the singleton colors
off $D$ can also be excluded, the mixed columns must pay **one
additional name**. My bet is that these extra payments are the
boundary terms missing from a weighted parity argument.

Try assigning a mod-two coefficient to each actual partition and
another to each witness of such an extra payment. Require zero
boundary at every partial pair, then require odd total on the
[interlacing faces](rainbow-pairs.md#counting-interlacing-pairs).
Write these equations first on the ten-point support. A solution
has to descend to triples and pairs with the *same* column order.
If it fails, extract a linear combination certifying failure and
ask which shared color the failed equations forgot. This can expose
the need for a new sign or a genuinely realizable local exception.
The [eight-point path](Lower-Path.md#using-the-path) provides a
second way to use any resulting active traces. Its five maximal
fours and four maximal triples must all be checked.

## Sources for a stronger argument

### A common selector in Math

The [directed recoloring lemma](../../../papers/08-Graph-Coloring/Multicoloring-Extension/paper.tex#L42-L65)
prices a change from a histogram $a$ of terminal supports to $c$
by the largest $c(U)-a(U)$ over upward-closed families $U$. This is
Hall deficiency when an old name can shrink to one contained
support. The decisive step in the [projected inverse theorem and
its counterexample](../../../papers/08-Graph-Coloring/Multicoloring-Extension/paper.tex#L102-L132)
is the quantifier
$$
       \forall P\ \exists a_P\in F_P\ \forall Q,\qquad
       h(Q)-h(P)\le \min_{c\in F_Q}D(a_P,c).
$$
Here $F_P$ is a fiber of full histograms with the same coarse
record $P$. One minimizer must work for every continuation. With
two classes of $b+1$ terminals, the separate sharp costs of merging
and separating are $b$ and two. A single starting pair of lists
cannot attain both for $b\ge2$. The proof distinguishes lists that
intersect from lists that are disjoint.

At orders 22–25 I would replace an optimized roster by a histogram
of **individual color supports** on chosen mark facets, ordinary
endpoints and exceptional sites. Include the blank support. Under
deletion the same support restricts by intersection. When actual
names are retained this gives exact linear equations for every
projected histogram. Use Hall inequalities for the further
relaxation in which names can be trimmed. Demand a single source
histogram for two incomparable deletions and their intersection.
Find a pair of deletions for which the efficient source types are
disjoint. That gives a disjunction just like the merging and
separating example, and it can be priced before enumerating whole
graphs.

The inverse theorem realizes translated tables on a graph one may
choose. Stahl fixes the graph and the palette size. Only the
necessary transport inequalities and the common choice transfer
directly. Even the common histogram on two projections can forget
a third-way conflict. Use the [six-unit decoding
argument](Lower-Six.md#four-residual-names-are-impossible-too)
where it applies. Low-order incidences there recover entire
supports, which makes changing the hidden representative detectable.

### Prescribe parity before matching in OpenAI's proof

In [OpenAI's construction of prescribed types](https://github.com/openai/math/blob/main/preprints/A-Torsion-Free-Group-Algebra-with-Zero-Divisors-September-23-2026/build/sections/types.tex#L16-L43)
the ordinary parts of opposite types meet in one or 129 letters.
The extra parts meet in zero or two. The cross-intersection is
therefore odd for **every** pair of types, while equal frequencies
still allow the inverse letters to be matched later. Random matching
controls the geometry after the parity has been settled.

Use that separation here. Encode permitted palettes on opposite
sides of a partial pair by binary incidence rows. A prescribed
cross-parity must survive every permitted change of representative.
Over $\mathbb F_2$, for a constant dot product on two sets of rows,
each within-side difference must be orthogonal to every opposite
row. Conversely these two orthogonality tests and one reference
product suffice. Test this on the allowed extensions **before**
trying to glue names through the whole complex. If a difference
fails orthogonality, its witness singles out two nominally equivalent
extensions that the next record should distinguish. The desired
odd quantity would count oriented comparisons or their correction
terms. The palettes of disjoint sites themselves have dot product
zero. OpenAI supplies the design principle. Constructing these
comparison rows with the correct boundary is open.

## How to try to escape rank five

The rank drop has a useful invariant. At rank $k$ and base demand
one a saving uses $n-2k+1+W$ names. At rank $k-1$ this is **three
names short** of the predicted price. In each maximal class the
transversal $(k-1)$-sets are intersecting, since two disjoint ones
have disjoint extensions. This is the [same calculation as at
five](Lower-Deficient.md#a-trace-count-in-every-order). Thus a
lower bound on the cost of the third saving one rank down forces
deficient traces everywhere. It need not be sharp to be useful.

The large goal is a descent theorem with an error term. From a
one-name saving construct intersecting records one rank down with
fewer errors than a three-name saving can afford. There are three
obligations. Bound the multiplicity of each deficit, find several
repairs per trace or classify the forced choices, and control how
often they conflict **in the same class**. The first is delicate
even at five. The pointwise inequality $c(X)\ge e(X)$ used at
sixteen has not been supplied here throughout 17–25. Keep the
positive-part sum with multiplicity until that gap is closed.
The [diagonal product identity](Diagonal-Loss.md#a-product-identity)
imports exact errors from $G$ to the categorical product $G\times H$
when the demand comes from $G$, the finite nonempty second factor is
vertex-transitive and there is a homomorphism $G\to H$. Equality on every diagonal imposes many linked conditions.
For example at six marks and ten ordinary points the [two-mark
layer](Diagonal-Loss.md#the-pair-layer-of-a-five-set-saving)
alone costs 360 losses with nine names, and equality forces whole
marked stars.

There is a second large target with a short statement. On a cube
of dimension $m=k+1$ put opposite signs at antipodes. Allow
monochromatic edges and one diagonal in each alternating square,
with the choices made antipodally. Can a monochromatic route use
$m-2$ distinct directions without ever using one twice? A diagonal
uses two. [One more step](monochromatic-steps.md#a-path-problem)
then gives the route needed for every fold on $2k+2$ points. The
argument already proves this through rank seven. A solution would
still leave larger orders.

A negative instance of the route problem would be valuable too.
The diagonals in a coloring come from distances between subsets
of **one** palette. Those distances are sums of cuts, one cut per
name. An arbitrary adversarial choice of diagonals ignores that
constraint. Test a failed route against the cone of cut metrics,
with equalities on antipodes, edge budgets and the lower bounds
on the other diagonals that are actually needed to obstruct routes.
Both diagonals can be cheap, so an unchosen diagonal is not
automatically expensive. Separate infeasible patterns by a linear
inequality on cuts. If a pattern passes, impose the integral
multiplicities and cardinalities at vertices. This supplies a
second obstruction even if the unrestricted routing conjecture
fails. The [tree collisions](sparse-directions.md#simultaneous-collisions)
and [centered variation on faces](face-centering.md#a-random-face-and-its-centered-tests)
already exploit two forms of that additional structure.

## Robustness and denominators

**Robustness.** At rank four, fold $4q-3$, with arbitrary added
point weights, one fewer name costs [35 at eight points, 30 at
nine, and 27 thereafter](distance.md#theorem). Every fold tolerates
26 losses. The exact finite-order costs at the other residues
remain a different question. [Two fewer cost 70](two-savings.md#theorem)
at the last residue, and [all larger savings](Multiple-Loss.md#theorem)
are sharp. At rank five the analogous complete-family guess already
fails for two savings. On fifteen points partition into five triples
and use the five triple majorities. The missed five-sets choose one
point of each triple, giving $3^5=243<\binom{10}5$. The
[second-saving bound](Second-Five.md#theorem) gives six losses with
up to four marks or through order thirteen. A useful next theorem
would give the right competition between stars and several majority
blocks, including stability when either wins. That would feed the
descent argument directly.

An audit changed this part of the proof. An all-point test omitted
forced payments while charging for marked demand. Use the
[corrected ordinary-ground test](Multiple-Loss.md#two-safe-tests-on-the-pairs),
the third saving to pay for simultaneous exceptions, and the
[marked radius audit](Marked-Radius-Audit.md#original-and-retained-orders).
The affine result at rank four has separate proofs. The independent
Lean work includes the [57 price margins](../stahl-four/independent-audit-2026-12-23/PriceKernelAudit.md),
[26 formula bridges](../stahl-four/independent-audit-2026-12-23/CNFMoreVerification.md)
and a [kernel checkpoint for propagation](../stahl-four/independent-audit-2026-12-23/RUPKernelCheckpoint.md).
It is important to distinguish the native replays from an end-to-end
kernel proof of every order.

**Denominators.** The [one-graph construction](../cost.tex#L30-L56)
realizes every rational polytope in a cube by marked events at price
three with degree at most four, including any one mark join. It
lifts the lattice points at every integral dilation. The
[optimal singleton scale](../cost.tex#L105-L150) is of order
$1+\log(q+1)/\log(2+\log(q+1))$ vertices for a reduced denominator
$q$. This is why a generic local-to-global theorem for all marked
graphs would face arbitrary integer polytope behavior. Any rigidity
proof for Stahl should name the Kneser feature doing the work.

Under simultaneous planarity, 2-connectivity, degree four, treewidth
three and pathwidth four, [a logarithmic construction](../tight-amplifier.md#theorem)
has the full price $3s+\lceil |A\setminus B|/q\rceil$ on prescribed
lists of size $s$, for every $q\ge1$. Joining the marks gives
$3+1/q$ fractionally and first tight fold $q$. A
[single switched host](../tight-amplifier-switch.md#a-programmable-interval)
realizes the interval $[6,29\cdot2^h-23]$. With switches away from
the marks, degree at most four and no $K_5$ minor after the full
join, [settings one and two together](../tight-amplifier-switch.md#the-first-two-settings-exclude-every-larger-denominator)
preclude a larger setting under the stated equal-mark hypothesis.
Can the lower endpoint be two? Analyze what a common separator must
remember through a reset. A state storing just the distance between
two lists is sufficient for the existing recurrence. A third list
may give a strictly richer state. Test all its joint support counts,
including unused names, against the seven possible nonempty supports.
An obstruction should explain why those extra states collapse in every
allowed host.

## Wild bets for a breakthrough

My first move would be to keep the original five-set names in
every attempted repair. The [six-trace obstruction](#six-traces-that-defeat-the-direct-transfer)
passes the local menu and total size tests while leaving even
one obvious ordinary site unpaid. It is a small test of whether
a new method can see the information that matters.

| What I would try | First result worth bringing back |
|---|---|
| [Neighboring deletions](#make-every-deletion-answer-to-the-same-names) and [optimal palettes on fifteen](#classify-the-equality-cases-one-order-earlier) | Force an incompatible pair of named restrictions, first in the three-excess case. |
| [Exchange squares](#force-one-frame-of-names-or-read-a-hidden-arithmetic-coloring) and [one correction across all patches](#turn-failure-to-glue-into-an-explicit-certificate) | Recover a palette from forced pair counts or extract a modular obstruction with a concrete nonzero carry. |
| [The quotient by stars](#prove-stahl-by-measuring-a-torsion-class) and [cycles of orders](#look-for-a-discrete-obstruction-on-the-space-of-cyclic-orders) | Prove a price bound unchanged by adding any full layer. |
| [Opposite defects](#let-defects-move-then-try-to-make-them-annihilate) and [exact counting](#count-all-common-realizations-without-listing-them) | Price a failure of exchange on the opposite five-sets, or eliminate a profile with a reproducible zero count. |
| [Support and loss](#break-the-robustness-problem-at-the-support-threshold) | Remove the bound on total support, or exhibit 242 misses at order fifteen. |
| [Denominators](#aim-for-the-sharp-leading-constant-in-denominator-growth) | Realize a comparison with asymptotically one vertex, or prove why optimality forces rank loss. |

The strongest new clue is a failure of **agreement**. On every
nine points we already have an exact way of meeting all the
four-set demands in the original names. On all sixteen points
every attempt must lose at least 126 payments. What kind of
color can look consistent almost everywhere and still cause that
much damage? The [one-name example](Star-Quotient.md#why-high-agreement-alone-fails)
is instructive. The family of all five-sets on nine points wins each
local vote with probability $21/22$, yet costs 70 deletions.
The test that detects it is to condition the vote on seeing both
ends of a conflict. This conditioning annihilates both votes.

### Make every deletion answer to the same names

Here is the [general construction](Star-Quotient.md#a-local-descent-in-every-rank).
In a saving at base one, take any $2k-1$ points. At every
$(k-1)$-set in them retain each name that recurs at two exterior
extensions. Those names meet the whole marked demand. The opposite
$k$-site removes enough names from circulation to force the last
repetition by a single unit. This works even with arbitrary point
weights and slack, provided there are at least two exterior points.

I would try to prove a quantitative extension theorem for precisely
these lists. Keep the full set of extension points for every
trace and name. Demand the correct list on each small ground by
the two-extension rule. Compare two grounds differing in one point.
A vote can change only at the threshold, with **one other exterior
witness** left. Follow that witness through the next exchange.
If two disjoint traces both win often for one name, expose their
union first. The resulting loss of votes has to be repaired by
other names, on a ground where the offending name is still
forbidden. Iterate with the actual witness sets. A return to the
first name has to satisfy all earlier disjointness constraints.

The bet is that persistent disagreement forces a small collection
of almost complete nine-point families, and then their opposite
sites overload the remaining names. The [sharp bound](Lower-Nine.md#permutation-bound)
for five extensions explains why this would matter. One such
family cannot alone pay 126. Four extensions, including conflicts
against compulsory transversals, are the first obstacle to this
classification. A decisive counterexperiment would give a dispersed
collection with large repair cost that also realizes the original
five-set rows. Independent lists of allowed repairs cannot decide it.

Run the same argument backwards from the fourteen-point grounds.
Every pair of ordinary points must change at least **27** units
of list membership under their exchange. A single ten-set sees
several of these exchanges on its opposite six facets. Their
total is the [same quadratic function of the facet counts](Star-Quotient.md#the-first-failure-of-agreement-at-sixteen).
Use those counts once, and retain the identities of the names
absent from the ten-set. In the six-mark case the ten ordinary
points are particularly revealing. A name used there is barred
from every marked facet. A name common to all marked facets is
barred from all one-mark sites. The [three-column bound](Lower-Six-Columns.md#applying-the-shortfall)
forces many of the names into the latter sites. The missing step
is a simultaneous bound for *neighboring* ten-sets, where the
roles of ordinary and marked facets change. This is a specific
place to try the witness exchange before attempting a global
agreement theorem.

### Classify the equality cases one order earlier

There is a way to turn every ordinary point into an equality
witness. Delete it in a least-order normalized failure. The
remaining $n-9+W$ names now attain the exact marked price on
$n-1$ points. This follows by completing the residual weights to
a uniform fold and using least order. Every name is still used.
Thus a failure gives a family of optimal palettes agreeing on
all common sites. Even **one** optimal palette on fifteen that
cannot extend is useful if its obstruction holds for an entire
structural class.

I would try the following inverse theorem. Show that in every
optimal fifteen-point palette at the surviving marks, some
specified demand is forced into a star, or that avoiding the star
forces a small, explicitly described family of exceptional lists.
A name centered at $y$ after deletion of $x$ has the transversal
pair $\{x,y\}$ before deletion. Thus the stars obtained at different
deletions must be edges of the *same* transversal graphs. Within
one maximal class those edges form a star or a triangle. There is
no permission to relabel separately for each $x$. The conjectural
part is the forced structure at equality. A census of all optimal
colorings would be far more than we need.

Start with the [independent uniform-completion audit](Trace-Completion.md#consequences-at-five-and-six-units).
With exactly three unreserved large classes, there are at most
seven small classes at five units and six at six units. At five
with seven small, the three excess centers consist of two different
marks and one ordinary point. First delete the ordinary point.
Keep both pairs of large classes at the repeated marks visible
when deleting the marks in either order. On the common thirteen
points compare the actual surviving exception lists, including
the outliers. The four small classes that incur a charge can
change from one projection to the next. Requiring their indices
to be the same would invalidate the comparison. A contradiction
here would test the inverse strategy in a sharply specified case.

### Look for a discrete obstruction on the space of cyclic orders

Put the sixteen points around a circle and keep just the sixteen
five-intervals. Every represented name has a common point on the
circle. Give each name a center, breaking ties freely. If it is
used on $t$ intervals it leaves $5-t$ holes in its local star.
A saving has exactly **19 holes on every circle**. The predicted
price would allow 24. The [calculation in every rank](Star-Quotient.md#what-one-cyclic-order-can-see)
also shows that a fixed vector of center counts valid around all
circles is impossible. Repeating the calculation in expectation
recovers only the old size bound.

Here is a topological gamble. Regard adjacent transpositions as
edges between orders. Across an edge only two intervals change.
Carry the names on the other fourteen literally. The choices of
centers in each order are intervals, small when the corresponding
name has few holes. Try to transport a choice through commuting
squares and the six-cycles from the braid relation. A return
which exchanges two forced centers needs somewhere to change
the assignment. Price that change against holes on the **same**
circle. The target is a theorem that at budget 19 one can choose
the center *counts* independently of the order, or directly a
lower bound of 24 for a coherent family with the wrong residue.

There are two ways this picture could fail. A transition can be
free when several centers represent the same intervals. And a
large total cost over a loop need not concentrate on one circle.
The first experiment should therefore retain the entire set of
allowed center choices on each of the six orders of three
consecutive points. Search for a closed sequence that changes
forced assignments with no increase in holes. If it exists,
identify which names have to be sparse **together** to allow
that sequence. This is where the global ban on a common point
in every trimmed class could enter. The circle argument covers
$n>3(k-1)$. The [cube problem](#how-to-try-to-escape-rank-five)
remains the more natural bet near $2k$.

### Prove Stahl by measuring a torsion class

My highest-risk bet for **all** ranks is to forget the fold.
In the [star quotient](Star-Quotient.md#one-optimization-for-every-fold-in-a-residue)
every color costs the number of sites it falls short of a full
star. The all-ones vector has order $k$. The entire conjecture
asks whether the cheapest nonnegative sum of intersecting columns
at $-r[\mathbf1]$ costs
$$
                  r\left(\binom nk-2\binom{n-1}{k-1}\right).
$$
All layers added to a putative counterexample disappear at once.
At sixteen distinguish 5187 from 6552. No limiting argument in
the fold is needed.

Look for a function $\Phi$ on the quotient, zero at zero, with
$\Phi(x+[1_F])-\Phi(x)\le A-|F|$ for every allowed family $F$,
where $A$ is a star size. Require equality with the displayed
target at $-r[\mathbf1]$. The exact distance itself would do, so
this is useful only if we can build $\Phi$ from simpler data.
An additive real functional kills torsion. Even a [small collection
of linear tests modulo five](Star-Quotient.md#a-limitation-of-linear-tests)
is provably too weak in the unrestricted problem. Allowing all
partial stars lets a single missing site buy any one coordinate
in the negative direction at cost one.

Here is the experiment I would fund. Keep an **integer** point
potential on each small ground and the remainders of its exchange
differences. Minimize the local charge over possible completions
with those boundary values. Couple overlapping grounds by charging
opposite amounts for each inconsistent boundary choice, then
eliminate the point potentials. A successful inequality must charge
zero for adding any full star. Simply averaging prices on smaller
grounds fails this test. A star centered outside the ground becomes
empty there and is charged a whole local star. Design the
correction for that case first. Then demand sharpness on every
permutation of the standard upper coloring. If these equalities
already contradict the proposed family of inequalities, increase
the boundary data before optimizing any constants.

A different route attacks a cheapest offending sum directly.
At rank five **every exact trimming of a minimum-mass first
failure** is [indecomposable under exchange differences](Star-Quotient.md#no-proper-balanced-part-of-a-first-failure).
Even one nonempty proper subcollection whose coverage is a constant
plus point weights is fatal. The [general palette decomposition](../packing.md)
searches for a subcollection with equal coverage at every vertex.
Here one can stop at the much larger space of point-weighted
coverages. Try to prove that every sufficiently cheap cancellation
of exchange differences has a proper cancellation. A counterexample
can be sought as a minimal integer relation among the actual
columns, with the size deficit as objective. A relation made of
signed or fractional copies would miss exactly the difficulty.

### Force one frame of names or read a hidden arithmetic coloring

For equal ratios the [vector-coloring argument, Theorem 4.2](https://arxiv.org/html/1610.10002v3#S4.SS1)
forces divisibility by reading the inner product at an intersection
of size one. Here $16/5$ and $23/6$ differ. Appending full layers
makes the ratios approach each other, while a discrepancy of one
name disappears in the normalization. Apply square differences
**before** normalizing. They erase every added star exactly.

Write $U$ for the trimmed incidence matrix, $H$ for the exchange
squares, $Q=(HU)(HU)^\top$. Only pair counts enter. The
[rigidity alternative](Star-Quotient.md#a-pair-record-either-identifies-the-palette-or-leaves-a-modular-relation)
gives two very different research problems.

* **Integral span.** On the full ground the pair record determines
  the entire palette up to permutation. For twelve names take eleven
  exchange rows, for thirteen take twelve. The Gram determinant
  must be the number of names times an integer square. Try to
  force a bad determinant using the same rows that witness changes
  of color under ordinary swaps. For a viable frame, the inner
  products with it determine every remaining exchange vector.
  Recover the binary columns before accepting a candidate. A
  positive semidefinite completion alone allows rotations that
  need not correspond to colors.
* **Failure of integral span.** Some nonconstant field weighting
  of the names makes their sum at every site a constant plus point
  weights. The ordinary sites then carry a single field value
  each, and the one-mark sites must use **two distinct names**
  with a prescribed sum. Try to show that the disjointness graph
  in each value class exhausts too many names for the next layer.
  At two values in characteristic two, a whole subpalette has a
  prescribed parity on every site. If that parity lifts to an
  integral point sum for its actual coverage, indecomposability
  ends the proof. Classify the sites at which the integral carry
  is unavoidable. The prime can also be odd, or large. The
  [minor test](Star-Quotient.md#a-pair-record-either-identifies-the-palette-or-leaves-a-modular-relation)
  detects finite index even at full real rank.

The speculative step is to **force** the frame or exploit its
failure using only small projections. On a deletion a name may
vanish or acquire a center. Keep its possible identifications as
a set of permutations, including all permutations of identical
restricted columns. Glue along a tree, then impose the remaining
edges using the *same* choices throughout. A cycle with forced
nonidentity product obstructs gluing. A flexible edge can remove
the obstruction, just as one interior count breaks the parity
constraint in the [path with a common neighbor](../parity.md#a-path-with-a-common-neighbor).
Finding a rigid cycle in each projection separately would prove
too little. The rotations allowed by every shared edge have to
be priced once.

### Break the robustness problem at the support threshold

The strongest clean wager here is an **exact** second-saving
law for rank five at unmarked demand one. I would bet on 252
misses through fourteen points and 243 from fifteen on. The
second number is small enough to beat the ten-point leave from
stars, and close enough that moving even a few exceptional sites
could upset the prediction.

There is now a [proof in a restricted model](Star-Quotient.md#a-support-threshold-for-the-second-saving).
Let each color be covered by an increasing intersecting rule on
a set of points. Charge each point once for every rule in whose
support it occurs. If this sum is at most $n$, any cover beating
252 sits inside the five disjoint triple majorities plus stars.
Even asymmetric rules and overlapping supports are allowed.
The [calculation](support_loss.py) relaxes complement counts and
the level bounds independently. Exactly one of 1,249 vertices
beats 252. This gives a useful instruction to a counterexample
search. **Force every choice of supporting rules to use more
than $n$ point occurrences.**

The research question is how to buy back the first repeated
point when there is no unused point to receive it. Try replacing
a cycle of shared points by private ones simultaneously, paying
for the sacrificed rule with sites already covered twice. On
the other side, deliberately search for a cycle which cannot be
uncoupled without uncovering private sites. Measure the actual
private sites of each name, as in the [exception calculation for
triangles](triangle-radius.md#proof). A family with huge formal
support but only a few private exceptions is an especially good
place to start. The first sharp result might be a stability
theorem saying that every improvement on stars needs five
almost disjoint majority blocks. An example at 242 would change
the entire agenda.

At higher rank, try to turn the coefficient minimization into a
general theory. For $h$ names saved at base one without marks the
excess sizes of disjoint supports plus the unused points sum to
$2k-2+h$, independently of $n$. For $h=2$ compare $\binom{2k}k$
with $3^k$ as soon as $k$ disjoint triples fit. At marked demand
the transposition argument requires comparing the two demands as
well as the two coverages. Splitting between equal-weight points
still decreases or preserves total positive shortfall, by
convexity. A split between unequal weights can move supply away
from the more expensive site. Keep the [loss vector and the fold
bounds](Star-Quotient.md#one-optimization-for-every-fold-in-a-residue)
until that asymmetry is paid for.

### Let defects move, then try to make them annihilate

The most useful new idea I found in OpenAI's work is to count
objects that violate the selection rule **in two complementary
places**. In [the paired lifts for cell-bounded contingency
tables](https://github.com/openai/math/blob/main/preprints/An-FPRAS-for-Cell-Bounded-Contingency-Tables-September-24-2026/build/sections/signatures.tex#L17-L52)
two positive weights agree on transversals and have different
roles off them. Write $z$ for the mass of transversals, $c_{ij}$
for the addition-lift mass with pair $i$ empty, pair $j$ double,
all others single. Under the [contracted signature conditions](https://github.com/openai/math/blob/main/preprints/An-FPRAS-for-Cell-Bounded-Contingency-Tables-September-24-2026/build/sections/signatures.tex#L302-L410),
even after prescribing some single choices,
$$
           4c_{ij}c_{ji}\le z^2,\qquad c_{ij}c_{jk}\le zc_{ik}.
$$
The first inequality reads the determinant on two groups after
contraction. The second lets defects travel. The [wrong-lift
example](https://github.com/openai/math/blob/main/preprints/An-FPRAS-for-Cell-Bounded-Contingency-Tables-September-24-2026/build/sections/signatures.tex#L272-L295)
explains why agreement on transversals alone is insufficient.

For Stahl, put a binary choice at each trace with two candidate
names. Weight a selection by $t$ to the number of conflicts, with
$0<t<1$. If the inequalities held, the least conflict counts
would obey $d_{ij}+d_{ji}\ge 2d_0$ and
$d_{ij}+d_{jk}\ge d_0+d_{ik}$ by taking lowest powers.
In particular two conflict-free opposite defects would force
a conflict-free selection. A single violation pinpoints exactly
where exchanging repairs is costly.

#### Six traces that defeat the direct transfer

This obstruction really occurs for five-extension lists of
maximal intersecting families. Set
$$
 X=1234,\quad Y=1235,\quad P=\{6,7\},\quad
 A=\{8,9\},\quad B=\{10,11\}.
$$
The six marks are $P\cup A\cup B$. The four middle traces are
$M_{uv}=P\cup\{u,v\}$ for $u\in A,v\in B$. The menus are
$$
          X:A,\qquad Y:B,\qquad M_{uv}:\{u,v\}.
$$
Each middle trace is disjoint from both end traces. The middle
traces meet each other. If the ends choose $u,v$, the middle
trace $M_{uv}$ has nowhere to go. Empty either end and double
the other, and all four middle traces can choose from the empty
side. Directly,
$$
 z=16t(1+t)^2,\qquad c_{XY}=c_{YX}=(1+t)^4 .
$$
For fixed choices at the ends the four middle factors are
$2t,1+t,1+t,2$. With one end double they are all $1+t$.
The first pair inequality fails already at $t=1/8$.

Here is the realization. For each $u\in A$ take all sites through
$u$ meeting $X$, the four exceptions $X+z$ for $z\in P\cup B$,
and the site $\{u\}\cup P\cup B$. Interchange $(A,X)$ and $(B,Y)$
for the other two names. These classes are intersecting and
maximal. A site missing $u$ must contain all of $X$ to meet the
classes through the four pairs, and must hit the last site.
A site through $u$ missing $X$ must contain the four extra points.
Each class has $1365-330+5=1040$ members.

Add four triple majorities on $P+i$ for $i=12,13,14,15$ and five
on the consecutive triples of the cyclic order $12,13,14,15,16$.
These nine maximal classes have 936 members each. At each middle
trace exactly four names are transversals, and at the ends none
are. Hence all six traces are deficient. The displayed menus
are exactly the remaining names with four or five extensions,
each with five. The aggregate capacity is **12,584 against
12,558 required**. Yet the ordinary site $12345$ receives nothing.
[Replay the example](defect_example.py) with `python3 -B defect_example.py`.

This example rules out a signature theorem based only on these
local menus, even with maximality and the aggregate price.
The [799 bound](Lower-Eight-Hundred.md#theorem) also excludes
this particular roster from a first failure. The useful gamble
is that *every* violation of the pair inequality consumes an
irreplaceable resource on the opposite sites. Search for the
cheapest realization of the same six menus that also pays those
sites. A correction would have to shrink the left side. Penalize the empty
and double states by the cost of restoring their actual lost
five-set payments. Then try to bound the sum of those penalties
over a circuit of exchanges. Merely counting conflict edges is
still a surrogate. The final comparison is to the cost of
deleting occurrences, including any compulsory transversals.

### Turn failure to glue into an explicit certificate

OpenAI's [latent lift factorization](https://github.com/openai/math/blob/main/preprints/The-Unique-Games-Theorem-September-23-2026/build/sections/02-latent.tex#L486-L527)
offers a different use of linear algebra. In the recursive gadget
a child change invisible at its output is invisible at the parent.
After factoring out these kernels, tuples of child translations
with zero first aggregate component can be lifted. This forces
**one correction shared by every child**. Surjectivity supplies
the translations on which this inference depends.

Try this on the [failed three-completion parity test](#the-first-failed-parity-identity).
Make a column for the signed difference of two actual local
assignments. Its entries are the changes of named incidence on
each overlap, plus the change of the candidate parity statistic.
Stack the overlap entries in a matrix $D$ over $\mathbb F_2$ and
put the statistic in a row $b$. Solve
$$
                           \gamma D=b .
$$
A solution gives a common boundary correction on the tested
changes. A failure gives a specific combination $Dz=0$, $bz=1$.
Now ask whether the changes in $z$ can be made simultaneously
from a single starting assignment. If yes, the boundary is
missing an observable. If no, the incompatible changes identify
a constraint that the linear test relaxed. Add the joint support
of the first incompatible names and repeat. A shared correction
still has to give the desired parity on one reference assignment
per component. There is no reason yet that all the formal
translations are realized by binary trimmings.

The radical goal would be a bounded set of overlap statistics
closed under this refinement in every rank. The general
[marked-polytope theorem](../cost.tex#L30-L56) is a reason to
expect this to fail without a Kneser-specific argument. A possible
source of finiteness is that each name must avoid the whole
disjoint neighborhood of every one of its occurrences. Try
proving that a minimal witness needing a new statistic loses an
available extension point each time it is lifted back through a
deletion. Such a descent would bound the necessary order of the
statistics by the rank.

### Count all common realizations without listing them

There is also a computational bet with an exact mathematical
endpoint. Write $x^F=\prod_{S\in F}x_S$ and let $\mathcal I$
contain every intersecting family, including the empty one. For
one fixed marked profile, the integer
$$
             Z_m=[x^d]\left(\sum_{F\in\mathcal I}x^F\right)^m,
             \qquad d_S=1+e(S),
$$
counts named exact trimmings. At sixteen one zero for each of
$m=12,13$, at the corresponding marks, would settle that order.
The formula is deliberately impractical. Its point is to specify
the integer that a faster calculation has to preserve.

Use one binary variable per site and name. Put an exact cardinality
constraint at each site and a factor forbidding two ones for each
name on disjoint sites. Try two ways of cutting the resulting
network, one grouping by name and the other by ground-set
deletion. In [Anthropic's grid contraction](https://github.com/anthropics/formal-math/blob/main/eth/README.md#L42-L53)
a binary swap splits into identity and a singlet term. Grouping
by the number of singlets gives operators with a bound on the
**product** of their two ranks. One can pay for the cheaper
direction separately in each summand. Our network has very
different degrees and no supplied grid. The first question is
whether the two decompositions of a single boundary can have
small rank product after grouping by permutations of names and
ordinary points.

First test the contraction on the separate six-trace selection
problem above. It must return zero at perfect conflict-free
selection and one at each opposite conflict-free defect. Then
return to the full incidence problem. Start with the six marked
facets and add the one-mark columns and ordinary sites. Track the dimension
after each addition and retain an explicit recombination map.
A signed calculation needs an exact zero certificate. Even many
zero residues can be explained by the permutations of unused or
interchangeable names. A sufficient bound for integer recovery
is $\prod_S\binom m{d_S}$, obtained by dropping disjointness.
A useful discovery would be a much smaller state space together
with the identities proving that it preserves the count.

### Aim for the sharp leading constant in denominator growth

Let $D(N)$ be the largest reduced denominator of a fractional
chromatic number on $N$ vertices. The [order of growth and the
open constant](../../../staging/marked-colorings/papers/01-fractional-chromatic-denominators/graph_faces.tex#L34-L41)
suggest trying for
$$
          \limsup_{N\to\infty}\frac{\log D(N)}{N\log N}=\frac12 .
$$
I would attack both directions. An obstruction coming from which
zero-one matrices can be optimal color classes of a graph would
be as significant as attaining the determinant bound.

There is a remarkably precise construction target in the
[positive Walsh register](../canopy.md#a-positive-walsh-register-with-no-unused-positions).
It has $2r$ counts $x,y$, with $y=Wx$ and $(Wy)_i=x_{i+1}$ except
in the last row. Since $W^2=rI$, normalization makes the initial
count have mass $1/Q$ with $Q=1+r+\cdots+r^r$. If one could
realize this compulsory event at price three, veto it with one
edge at a price increase at most $1/Q$, and use **$2r+o(r)$
vertices in total**, the new reduced denominator would be at
least $Q$. Indeed a positive rational increment over three is at
least the reciprocal of the new denominator. This would attain
the upper constant along that sequence. The existing gadgets
supply the arithmetic. Achieving that vertex count is the leap.

There is a [rank obstruction](Star-Quotient.md#a-rank-cost-for-forcing-rare-events)
to doing it by simply shrinking every gate. At price three, $t$
vertex-disjoint triangles leave at most $N-t+1$ independent
positive columns at a basic optimum. A compulsory mass $1/Q$
therefore requires $Q\le(N-t+1)^{(N-t+1)/2}$. The target above
forces $t=o(r)$. The same applies to the rank of all differences
of saturated clique rows. Try making the comparisons themselves
the tight vertex equations, with only a sublinear number of
auxiliary vertices. The [two halves of a Walsh address](../canopy.md#a-register-whose-two-halves-can-be-read-independently)
already give a reason to hope that the expensive shared data can
be small. They leave the cost per comparison unresolved.

A more dangerous experiment is to dispense with the register.
Take a nonsingular binary matrix $A$ and try to make its columns
the supports of an optimal coloring. For the square, fully tight
case test
$$
  x=A^{-1}\mathbf1>0,\qquad y=A^{-\top}\mathbf1>0.
$$
Join two rows by a graph edge exactly when they never occur
together in a column. This is the most restrictive graph that
keeps all the columns independent. Every independent set must
have $y$-weight at most one. If this fails, deleting edges cannot
fix it for the given $y$. If it succeeds, primal and dual values
agree. Inspect the **reduced denominator of**
$\mathbf1^\top A^{-1}\mathbf1$. A large determinant can cancel
almost completely in this scalar. Regular matrices illustrate
the danger immediately, and random dense columns usually put
every row pair together, destroying the graph.

The inverse problem is to design many large allowed supports
whose pairwise co-occurrences create very few additional heavy
independent sets. Try a small set of auxiliary rows to distinguish
the supports, and ask how much rank must be spent to enforce the
missing pairs. An upper-bound program would show that a
near-extremal determinant forces either a heavy unintended set
or a large common divisor in the scalar value. A decisive first
example would have all three properties at once, a large
determinant, little cancellation and an explicit optimal dual
certificate.

Finally keep three arithmetic scales separate. The reduced price
denominator can be tiny while the first tight fold and the
[least eventual period](../periods.md#theorem-1-exact-onset-bound-and-least-period)
are large. In the optimal face take just the independent-set
columns occurring in some **exact** optimum. The order of
$\mathbf1$ modulo their integer span equals the gcd of the tight
folds. Every exact tight palette gives one divisibility. Conversely,
average rational exact optima using all those columns and clear
denominators. Every used column has weight one under a fixed optimal dual,
so a signed representation of $s\mathbf1$ has total coefficient
$s\chi_f$. Adding enough copies of the positive integral palette
makes all coefficients nonnegative. The resulting palette and
the added copies alone realize tight folds differing by $s$. This gives the other divisibility.
The first tight fold still asks for nonnegativity without the
buffer. This is the same distinction that makes the star quotient
hard. Try to force a large gap between these scales inside the
[planar degree-four construction](../tight-amplifier.md#theorem),
where costs are explicit at **every** fold. The existing joined
amplifier makes all three equal to $q$. That gives a control case
for a new separator with more than two marked lists.

## What to preserve on resumption

Keep the ten targets, the two surviving mark counts at sixteen,
the three surviving local support cases without a five-extension
option, and the three-way parity failure in view. A useful first
paper would settle the compatibility of repairs at sixteen. A more
ambitious one would turn either forced overlap or a failed parity
equation into a quantitative loss at the next rank. A counterexample
to an intermediate lemma should come with the smallest common
incidence table that realizes it, so the next attempt can see which
hypothesis was lost.

The checkers and their scopes are indexed in the
[working guide](HANDOFF.md#ten-joint-tests).
The [earlier verification note](Verification-December26.md) records
the frontier when it was run. The later order-27 and order-26
certificates, the [matching-before-payment proof](Opposite-Repairs.md#matching-before-payment)
and the [mass-eight exclusion](Lower-Mass-Eight.md#theorem) supersede
its counts of open cases. Keep the original checks reproducible,
and record the first failed hypothesis when transferring any of
these arguments.

**Checks for the new sections.** The [support enumeration](support_loss.py)
and [opposite-defect calculation](defect_example.py) both passed.
They test the restricted result and counterexample respectively.
The [uniform completion audit](Trace-Completion.md#results-and-scope)
through `5039283ec` and the technical notes through `36d1a6205`
are included above. The first concrete experiment is to impose
the same fifteen-point equality restrictions and all the 27-unit
swap inequalities on the five-mark, seven-small, three-excess
case. A counterexample must satisfy the original five-set demands.

**Earlier replay status.** The combined rank-five verifier
finished with [961 certified profiles](five.txt), giving fold eleven
throughout the ten orders. The separate [unit-profile
check](lower16_unit_profiles.py) passed and lowers sixteen to fold
six. The exact order-26 replay has least numerator 1,069,520
in units of $10^{-7}$. The [separate order-26 script](replay-order26.sh)
also collects the subsidiary checks. Its prerequisite stage passed.
The repeat of its rainbow stage stopped during the order-24 cases.
The separate [rank-four distance replay](replay-distance.sh)
passed the bounds, small and middle stages and stopped during the
last retained-ground search at twelve. Those two repeat runs were
interrupted at handoff. Neither is recorded as a complete fresh pass.
