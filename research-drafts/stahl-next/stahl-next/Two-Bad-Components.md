# Two forced changes still give a strict rank comparison

Nick Etz and Jason Gray, with research assistance from OpenAI.

## The theorem

Fix six points outside a matching in an antipodally colored
middle layer. As in the [rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum)
call the colors with a fixed triple of outside points a row.
Take rows $R,S$ differing by one exchange. Let $f,g$ denote
their transversal colors, with polar graphs $V,W$.

Assume $f$ is quadratic and $g$ is quadratic on each pattern
of pair counts. Suppose $V$ has precisely **two bad components**,
meaning components with all degrees even on which flipping the
component changes color. If there is no one-change geodesic to
a complement, then
$$
                       \operatorname{rank}W
                         <\operatorname{rank}V.                \tag{1}
$$
The other row colors are unrestricted, subject to antipodality.
By complementing the second triple this handles any two
distinct noncomplementary triples when all the sections in
question are quadratic.

## A four-corner constraint

Suppose a monochromatic prefix in row $R$ has left two pairs
$u,u'$ and $v,v'$ unexchanged. Assume that all four terminal
transversals are possible, with the other terminal choices
unchanged, and the colors there are checkerboard. The prefix may
depend on the terminal choices, including its color. Write $\chi$
for the checkerboard colors. Continue to assume there is no
one-change path to a complement.

**Every row differing from $R$ by one exchange has colors
$1+\chi$ on these four corners.**

For each mixed state of the two pairs in $R$, its color fits
one checkerboard diagonal, allowing both flips by two
monochromatic exchanges in either direction. At both corners
of that diagonal all the neighboring rows must therefore have
the opposite color, by appending a single anchor exchange to
get length $m-2$. If the two mixed states have different colors,
we are done.

Otherwise call the common mixed color zero and choose names so
$uv,u'v'$ have color one. Suppress all previously exchanged
points and write $S=R-a+b$. Suppose $S+u+v$ has color one.
So does $S+u'+v$ by the diagonal constraint. Choose $a'\ne a$
in $R$. The path
$$
 R+u+v\ \longrightarrow\ S+u+v
 \longrightarrow\ S+u'+v
 \longrightarrow\ S-a'+u'+v+v'
$$
forces its last vertex to have color zero. Now take
$$
 R+u+v'\ \longrightarrow\ R+v+v'
 \longrightarrow\ R-a+u'+v+v'
 \longrightarrow\ S-a'+u'+v+v'.
$$
The first, second and last vertices have color zero. Thus the
third vertex $R-a+u'+v+v'$ must have color one. The same
argument through $S+v+v'$ as middle vertex forces color one
there too. But then
$$
 R+u'+v'\ \longrightarrow\ R-a+u'+v+v'
 \longrightarrow\ S+v+v'
 \longrightarrow\ S+u+v
$$
is monochromatic. Each three-step continuation here would
give length $m-2$, a contradiction. Interchanging the two
ends in both pairs handles $u'v'$ as well.

## The available prefixes

Write $C,D$ for the bad components, $F=C\cup D$, and $N$ for
the other vertices. Use subscripts for principal matrices or
parts of vectors. The function $f$ is additive across the
components. On $N$ let $G$ be the starts of monochromatic
transversal paths to the complement, nonempty by the
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).

On $C$ take any $i\in C$. Let $T_i$ be the points admitting
a monochromatic path on the cube flipping $C-i$ once each,
keeping $i$ fixed. It contains both choices of $i$ whenever
it contains either. Indeed reversal and complementation of
such a path changes just this bit at its start and preserves
monochromaticity by the component complement rule. It is
also nonempty. If $C-i$ is nonempty, each of its components
has a former neighbor of $i$ and hence an odd degree, so the
order lemma applies for either fixed bit.

Write $T_C=\bigcup_{i\in C} T_i$ and define $T_D$ similarly.
These sets have full affine span on their respective coordinates
by the two choices for every $i$. Each $T_i$ is invariant under
translation by $\ker V_C$, since such a translation changes the
quadratic by a constant. The analogous facts hold on $D$.

The four-corner constraint gives, for the colors $g'$ of
**every** row differing from $R$ by one exchange,
$$
               g'=1+f\quad\text{on }T_C\times T_D\times G.     \tag{2}
$$
Indeed reverse the available paths to make the specified
points terminal. The two remaining directions are free and
have checkerboard colors since the complementary flip on
each bad component changes color while the other steps in it
preserve color.

## Comparing the forms on the bad components

The polars of $f,g$ have zero cross terms between $C,D$,
by (2) and full affine span. We show that $W_C$ is a subgraph
of $V_C$ containing all or none of the edges of each cycle.

Fix $i\in C$. The difference of $g+f$ under flipping $i$
vanishes on the two-choice sets used in (2). Hold $N,D$ fixed
at any indicated points. On $C-i$ the resulting affine
function vanishes on all monochromatic transversal starts for
the restriction of $f_C$ with $i$ fixed. By the
[affine span calculation](Affine-Starts.md#the-exact-affine-span-with-one-transversal-path)
for paths staying in the cube, its linear part is a sum of
vectors of degree parities on the components of $C-i$. Each
such vector is exactly the old adjacency to $i$ on its
component, since all degrees in $C$ were even. Thus inside
each branch of $C-i$ the new adjacency to $i$ is either the
old one or zero. The two incident edges of any cycle lead
into the same branch, which gives the claim.

Let $J_C=V_C+W_C$ be the remaining edges. Both subgraphs
have all degrees even, by decomposing $V_C$ into cycles.
The spans of the vectors $e_i+e_j$ on the two respective
edge sets intersect trivially. Indeed any equality of sums
yields an even subgraph of $V_C$, hence a sum of cycles
each lying entirely on one side. Thus the two sums were zero.
The column spaces of $W_C,J_C$ lie in those two spans by
evenness. Consequently $\ker V_C=\ker W_C\cap\ker J_C$
and, by symmetry, the ranks add. Applying the same proof on
$D$ gives
$$
        \operatorname{rank} W_F\le\operatorname{rank} V_F,
              \qquad\text{with equality only if }W_F=V_F.      \tag{3}
$$

## The full rank inequality

Use the [insertion construction](Rank-Contact.md#a-bound-from-one-family-of-orders)
on $N$ to get
$$
  B\subseteq\mathbb F_2^N,\qquad L=B^\perp,\qquad
  y_0+L\subseteq G,\qquad U\subseteq L,\qquad
  V_N U=B,\qquad \dim U=\dim B+\dim\ker V_N.
$$
Write $E=W_{NF}$ for the block with rows in $N$ and columns
in $F$. Relation (2) for $g$ implies
$$
                         W_N U\subseteq B,\qquad
                         \operatorname{im}E\subseteq B.        \tag{4}
$$
Indeed taking two differences in $L$ gives
$(W_N+V_N)L\subseteq B$. Taking one difference in $L$ and the
other between any two allowed choices of $F$ gives the second
inclusion by full affine span.

In particular $E^\top U=0$. Regard $B$ as supported on $N$.
We have $W(U\oplus\ker W_F)\subseteq B$, so
$$
   \dim\ker W\ \ge\ \dim\ker V_N+\dim\ker W_F
      \ \ge\ \dim\ker V.
$$
Here and below the summands are placed on their indicated
coordinate sets. In case of equality, (3) and the dimension
count give
$$
                   W_F=V_F,\qquad
                   W^{-1}B=U\oplus\ker V_F.                    \tag{5}
$$
In particular for **every** choice of $F$ we now have
$g=1+f$ when $y\in G$ on $N$. Their sum is affine on $F$
at fixed $y$ and constant on a set of full affine span by (2).

## Compressing the two bad components in case of equality

Keep one pair $i\in C$ and one $j\in D$ as markers and write
$M=\{i,j\}$. Choose $z\in T_i\times T_j$ on $F$. We seek a
monochromatic geodesic for $g$ on the pairs $N\cup M$, keeping
the other pairs fixed, with starting points of the form
$$
         y\in y_0+L,\qquad
         z+a+t\text{ on }F,\quad a\in\ker V_F,\quad
                                 t\in\mathbb F_2^M.            \tag{6}
$$
Both the starting and the ending choices on $F$ belong to
$T_i\times T_j$. The frozen choices on $F-M$ may vary until
we have chosen the start. This freedom is important.

Let $W'$ be the principal matrix of $W$ on $N\cup M$. A
direction of change in the gradient on these coordinates
arising from (6) is a vector in the subspace
$$
   J=W'(L\oplus\mathbb F_2^M)+
                     \{(Ea,0):a\in\ker V_F\}.
$$
The last zero follows from (5). We claim that
$$
                       J^\perp\subseteq U\oplus\mathbb F_2^M.  \tag{7}
$$
Take $(q,s)\in J^\perp$. Pairing with $W'L$ gives $W_Nq\in B$
since the marker columns of $E$ belong to $B$. Pairing with
the last summand of $J$ gives $E^\top q\in\operatorname{im} V_F$.
Choose $p$ on $F$ such that $V_Fp=E^\top q$.
Then $W(q,p)\in B$ by (4) and (5), so (5) gives $q\in U$.

The right side of (7) is totally isotropic for $W'$ by (4)
and the absence of an edge between the two markers. Choose an
order for $W'$ by the [isotropic order lemma](Common-Orders.md#increasing-rank-on-an-isotropic-subspace)
on this space. Write $A'$ for the insertion matrix. Varying the
starting choices (6) and the insertions, the attainable change
vectors on $N\cup M$ form a translate of
$J+\operatorname{im}A'$. Its annihilator $H$ is contained in
$U\oplus\mathbb F_2^M$ by (7), and consists of vectors constant
on the components of $W'$ by the order lemma.

For completeness use the [simultaneous-start step](Rank-Contact.md#equality-gives-a-simultaneous-start)
as follows. Choose coordinates restricting to a basis of
$H^*$. Some attainable change vector is supported on these
coordinates, since they can represent its prescribed functional
on $H$. There is at most one change per component. The number
of changes is even, because at both ends $g=1+f$, the $N$
choices give equal $f_N$ colors and the two marker flips
together preserve $f_F$.

Pause each changing component just before its change and each
other component at its start. The changing bits at this pause
have checkerboard colors. Reversing the component paths
indicated by any $h\in H$ keeps the starting point in (6),
without changing the frozen choices. Pause reversed constant
paths at their new ends. Thus the only change at the pause is
to reverse the indicated changing bits, which can be chosen
independently by the basis property. Use the
[checkerboard step](Matching-Sections.md#the-checkerboard-step)
to cross these pairs monochromatically, then finish all the
remaining constant segments. This constructs the desired
geodesic on $N\cup M$.

## The contradiction

At its starting point the choices of $F$ belong to
$T_i\times T_j$. Prepend monochromatic paths flipping $C-i$
and $D-j$ to arrive at these choices, leaving the two markers
and $N$ fixed. The paths exist for $f$ by definition and work
also for $g$, since $g=1+f$ on the entire $F$ cube at the
chosen $y\in G$. We have obtained a monochromatic geodesic in
row $S$ flipping all points off the six anchors, with initial
choices belonging to $T_C\times T_D\times G$.

At these initial choices (2) gives the same color in $S$ and
in any other row $S'$ differing by one exchange from $R$.
Choose $S'$ differing by one exchange from $S$ too, for
instance by keeping the same departure from $R$ and changing
the arrival. Traverse the geodesic backwards in row $S$ and
make that exchange to $S'$. This is a monochromatic geodesic
of length $m-2$, a contradiction. Equality is impossible, as
required.
