# Every matching needs at least eight directions in its cubic terms

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Give the $m$-sets of $2m$ points an antipodal binary coloring
by a polynomial of degree at most three over $\mathbb F_2$ in
the point indicators. On a perfect matching, use the $m$ binary
choices of one point per pair as variables. The **cubic support**
is the union of the triples of variables with nonzero cubic
coefficient.

**If some matching has cubic support of size at most seven,
there is a one-change geodesic to a complement.** There is no
bound on $m$, the quadratic terms or how they meet this
support. The path can use the whole middle layer.

Here is the reduction in arbitrary support size. A failure on
the layer forces a coloring on the cube of just the support
which fails on ordinary single-bit flips. Its cubic terms are
unchanged. If there is a quadratic term joining the support to
its exterior, there must be **two** such failing cube colorings
differing by a nonconstant affine function. We use this extra
condition to rule out the two exceptional cases at seven.

## Projecting the quadratic directions onto any specified set

Fix one matching. Denote the transversal bits by $(y,x)$, with
$y$ indexed by a nonempty set $A$ and $x$ by all other pairs.
For this reduction we need just two assumptions.

1. On the transversals the coloring is $F(y)+Q(y,x)$, with $Q$
   quadratic and $F$ arbitrary.
2. When all but one of the $A$ pairs are fixed to prescribed
   singletons, the remaining coloring is quadratic in the
   singleton choices for each pattern of pair counts.

In a cubic take $A$ to contain the cubic support. The second
assumption holds even with **two** of the $A$ pairs left free.
Indeed the coefficient of any three singleton choices is
independent of all other counts and choices by the
[third difference test](Matching-Sections.md#a-cubic-test-and-parallel-classes).

Reserve any one $a\in A$. As long as a remaining $x_i$ has a
nonzero coefficient of $x_i y_j$ with $j\in A-\{a\}$, impose
$$
                         x_i=y_j+\delta_i
$$
with **either** binary constant $\delta_i$. Substitute and
remove $x_i$. This retains antipodality and adds only terms of
degree at most two to $F$.

A flip of $y_j$ in the smaller cube lifts to two flips with
exactly the same number of changes. Indeed the square on
$x_i,y_j$ has odd color sum at every fixing of the others.
If the two diagonal ends have the same color, one intermediate
vertex has that color. If the ends differ, either intermediate
vertex gives one change. Other flips are unaffected. Reversing
all substitutions therefore lifts any ordinary cube path with
no extra changes. Each removed coordinate flips together with
the coordinate to which it was assigned.

Write $z$ for the remaining $x$ coordinates. Our restricted
transversal coloring is now
$$
                      K(y)+G(y_a,z)                         \tag{1}
$$
where $G$ is quadratic and $K$ agrees with $F$ above degree two.
By antipodality $G(y_a,z)+G(1+y_a,\bar z)$ is independent of
$z$ and therefore constant, say $p$. Indeed the two values
for $y_a$ agree by complementing both arguments. Put
$$
                      H(y)=K(y)+p y_a .
$$
This is antipodal.

**Every one-change geodesic to a complement for $H$ on its
ordinary cube lifts to a one-change Johnson geodesic.** At the
flip of $a$, take $a$ and all the $z$ pairs together, with
the other choices fixed at their prescribed values including
the substituted bits. The complement difference on this
block of pairs is constant, equal to the change of $H$ in
direction $a$ at this step by (1). Assumption 2 and the
[matching theorem](Matching-Sections.md#the-theorem)
give a Johnson geodesic on the block between complementary
transversals with exactly this number of changes. Use reversal
to start with the prescribed value of $y_a$. Before this block
hold $z$ at its starting transversal, and afterwards at its
ending transversal. The steps on all other $y$ coordinates
have their prescribed changes independently of which of these
transversals was chosen, by (1). Lift those steps through
the successive square substitutions. Every original pair is
used exactly once, with the block using all its points in a
shortest path. This proves the lifting assertion.

## Varying a substitution

The positions of all available quadratic terms are independent
of the choices $\delta_i$. In particular, the same sequence of
substitutions works for every choice of the constants.

If even one substitution was made, change the constant in the
**last** one. The resulting two $H$ differ by a nonconstant
affine function. In fact write the last substitution as
$x_i=y_j+\delta_i$. Just before it, the coefficient of $x_i$
as a polynomial in the other bits is affine with coefficient
one at $y_j$. So changing $\delta_i$ adds an affine function
with coefficient one at $y_j$ in (1). Passing to $H$ can
adjust the coefficient at $y_a$ but cannot affect this one.

Thus, if $|A|\ge2$ and there is any quadratic term joining
$A$ to its exterior, reserve a direction different from its
endpoint in $A$. Under failure we obtain two failing $H$ as
claimed. More generally, varying **all** the substitution
constants gives an affine space of failing colorings modulo
additive constants. Indeed the dependence of each resulting
linear coefficient on the constants is affine, and the
quadratic coefficients are independent of them. Here is its exact dimension.
Write $B$ for the original $x$-by-$y$ cross matrix and $V$
for the polar matrix on the original $x$ bits. Let $P$ have
one row per original $x_i$, the unit row at $j$ if it was
assigned to $j$ and zero if unassigned. Then the dimension is
$$
                  \operatorname{rank}(B+VP)_{*,A-\{a\}}.       \tag{2}
$$
For an assigned $i$ the change of its constant adds the
corresponding row, on the indicated columns, by substituting
in the quadratic. The unassigned rows vanish on these columns
by the stopping rule. The missing coefficient at $a$ is
determined since the difference of two antipodal colorings
is complement invariant. In particular (2) is at least
$\operatorname{rank}[V\ B_{*,A-\{a\}}]-\operatorname{rank}V$.

## A finite cube lemma

On a cube of six or seven directions take an antipodal
cubic such that every direction occurs in its cubic terms
and each such term has another disjoint from it.
Call it failing if no ordinary geodesic to a complement has
one change. The following assertions hold.

* There are no failures in six directions.
* In seven directions no two failures differ by a nonconstant
  affine function.
* Every failure in seven directions has a square on some
  directions $i,j$ with the following properties. Each of
  its two diagonals has equal colors at its ends. From **each**
  corner there is an ordinary path using each remaining
  direction once, with one change.

Here is the application before the finite proof. Suppose
the conclusion of the theorem fails, and let $A$ be its
cubic support on the specified matching. By the
[disjointness theorem](Disjoint-Cubic-Terms.md#one-cubic-term-tests-all-the-others)
it has at least six elements and every term has a disjoint
partner. Apply the projection with this $A$. The lemma leaves
only seven directions. There can be no quadratic term joining
$A$ to the other bits, by varying a substitution. Hence
the original transversal coloring splits as
$$
                            K(y)+G(x).
$$
Write $p$ for the constant complement difference of $G$.
The projection with **any** reserved $a$ is $K(y)+p y_a$.
If $p=1$, two such choices again contradict the lemma.
Thus $p=0$ and $K$ itself is failing.

Choose the square in the last part of the lemma. Hold its
other five bits at their fixed values. On the $i,j$ pairs
and all exterior pairs, the complementary transversals
always have equal colors, since $p=0$ and both diagonals
have equal ends. This block is quadratic on all pair-count
sections, by the two-free-pair observation above. Use the
[matching theorem](Matching-Sections.md#the-theorem)
to obtain a monochromatic geodesic there between complementary
transversals. Whatever its terminal corner in the square, the
remaining five flips can now be made with one change. This
gives a geodesic to a complement, proving the theorem.

## Finite proof and replay

Use [cubic_support.cpp](cubic_support.cpp). For $n=6,7$ put
$d=n-1$. An antipodal cubic on $n$ bits has the form
$$
                 h(u,t)=q(u+t\mathbf1)+t
$$
for a cubic $q$ on $d$ bits. A one-change geodesic for $h$
exists exactly when a geodesic to a complement for $q$ has
at most one change. Indeed rotate the path to flip $t$ last,
appending the removed part complemented, and complement
the path if needed to start at $t=0$. Conversely append
the last flip, using antipodality for the change count.

Enumerate every choice of cubic terms of $q$. Each triple
adds to $h$ the four triples on it and the last direction,
by expansion. Keep systems covering all $n$ directions and
with a disjoint partner for every term. Reduce by permutations
of all $n$ directions using the orbits generated by adjacent
transpositions. The cubic terms of $h$ not containing the
last direction always recover the cubic terms of $q$.

For each retained representative the constant can be ignored.
Translation of any of the first $d$ bits changes the quadratic
coefficients of $q$ by the vector of pairs extending that bit
to a cubic term. Row elimination therefore permits setting the
pivot entries to zero. Enumerate all other quadratic and all
linear coefficients. These reductions preserve the square
test and paths. For testing the assertion on affine differences,
two colorings of interest can be normalized together, since
they have the same cubic and quadratic parts. Their difference
on $t=0$ must still be nonconstant. An affine difference
depending only on $t$ could not be both nonconstant and
complement invariant.

For each $q$ the ordinary path test keeps three bit masks
of possible current vertices after a given list of flips,
for all-zero, all-one and zero-then-one paths. Reversal
covers the other order of colors. At each new flip transport
each mask, retain its allowed final color and allow zero
paths to enter the third mask on a one. All orders are tried
until success or exhaustion. Among failures the program checks
uniqueness of the linear part at fixed quadratic and cubic
parts, and checks the square assertion directly on $h$ by
trying pairs, squares and suffix orders. To replay use

~~~sh
g++ -std=c++17 -O2 cubic_support.cpp -o /tmp/cubic-support
leancap-run /tmp/cubic-support
~~~

| Directions | Eligible triple systems | Orbits | Polynomials tested | Failures |
|---:|---:|---:|---:|---:|
| 6 | 31 | 3 | 6,144 | 0 |
| 7 | 380,264 | 181 | 6,717,440 | 2 |

The last column counts failures after the stated reductions.
The two records, in the verifier's binary coefficient masks
for cubic, quadratic and linear parts, are $(1536,0,63)$ and
$(520157,656,63)$. Their triple systems have permutation
orbits of sizes 70 and 30 respectively.
