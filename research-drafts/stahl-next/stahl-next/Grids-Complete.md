# A sharp 90 for disjoint transversal pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

On twelve points let green, red and blue be three intersecting
families of five-sets. Suppose green meets a pair $I$ and red a
disjoint pair $J_0$ in every member. There are at least **90**
uncovered sites, even restricting to the following 560. Write
$V$ for the eight remaining points. Use

* all $C+t$ with $C$ a four-set of $V$ and $t\in I\cup J_0$,
* for every triple $Q$ of $V$, the block of four grid sites
  $Q+i+j$ for $i\in I,j\in J_0$ and the site $V\setminus Q$.

It suffices that the tested sites admit a choice of retained
labels satisfying the pair conditions. This follows by discarding
all untested sites and unused labels before applying the theorem.

For sharpness take strict majorities on disjoint blocks of sizes
three, three and five. Choose $I,J_0$ inside the two triples.
A miss uses the spare point, two points of the five-block and
one from each triple. This gives 90 and all of them are tested.

Together with [overlapping pairs](Shared-Pair.md#a-sharp-105-on-twelve-points)
this settles the case where two of the families have transversal
number at most two.

## A budget on the 56 triples

Retain one label per covered site. Let $D$ count the losses on
the tested sites and suppose $D\le89$. Use the
[two bounds for arbitrary grids](Grid-Neighborhoods.md#two-bounds-for-arbitrary-grids).
To recall their notation, a side $C$ is a four-set of $V$, with
$g,r,b$ green, red and blue extensions and $u=g+r$. A cut is
a pair of complementary sides. A side is doubled if $g=2$ or
$r=2$. Count cuts with a doubled side by $c$ and cuts with a
side having $u\ge3$ by $e$. At a cut write $l$ for its losses,
$s,t$ for the two projection scores and
$\delta=\sum(l+s+t-4)$ over the cuts. Each summand is
nonnegative, and is positive if there is a side with $b=0$
which is not doubled.

Write $G,R$ for the triples with a fully covered block and
an entirely green or entirely red grid, respectively.
Use $F=G\cup R$ and let $m$ count the triples of $F$ disjoint
from some side with $u\ge2$. Write $H$ for the triples missing
at least one nonblue color on their grid, and set
$$
 Z=H\setminus F,\qquad h=|Z|.
$$
Write $L$ for triples missing both nonblue colors and $P$ for
those with all four grid sites blue. Thus $P\subseteq L\subseteq Z$.
The [six-grid bound](Disjoint-Pairs.md#theorem) and the two
bounds just cited give
$$
 \begin{aligned}
 m&\ge6,\qquad 65-e+\min(70-c-\delta,49)-m\le89,\\
 h+\delta+|L\setminus P|&\le29.
 \end{aligned}                                                   \tag{1}
$$
Keep also the slack in the second projection, whose forbidden
intersection $K_2$ has size at least $\sum t-40$. The proof
charges $|K_2|$ on top of $h$ and $|L\setminus P|$. Hence
one can add $(40-\sum t)_+$ to the left of the second line.
For $k$ the number of sides with $g=r=2$, one has
$\sum t\le35+k$, since only these sides are eligible for the
first label in this projection. Thus
$$
                 k\ge h+\delta+|L\setminus P|-24.               \tag{2}
$$

## Enumerating neighborhoods first

Let $N(X)$ denote triples disjoint from some member of $X$.
A triple in $N(G)$ cannot have any green on its grid, because
the opposite cell of a disjoint green grid would conflict.
The same argument applies to red and to an entirely blue grid.
In particular $G,R,P$ are each intersecting. Put
$$
 A=N(G),\quad B=N(R),\quad J=A\cap B,\qquad
 Z_0=(A\cup B)\setminus F.
$$
Then $Z_0\subseteq Z$ and $J\subseteq L$. Writing $\alpha(J)$
for the maximum size of an intersecting subfamily, (1) gives
$$
             |Z_0|+|J|-\alpha(J)\le29.                         \tag{3}
$$

For a fixed neighborhood $A$, the largest intersecting family
with this neighborhood is
$$
 M(A)=\{Q\notin A:N(\{Q\})\subseteq A\}.
$$
Indeed it contains every possible original family, and any two
members meet since neither is in $A$. Call $M(A)$ the closure.
Generate every possible $A$ starting with the empty family
and adjoining $N(\{Q\})$ for any $Q\notin A$. This adds a triple
meeting all triples used so far. Conversely every ordering of
any intersecting family gives such a sequence. It suffices
to extend one representative per orbit under permutations of $V$,
recording the whole orbit for the next step of the proof.

Use the larger closure first, breaking ties by orbit number.
For $A$ use an orbit representative, for $B$ use every row up
to the stabilizer of $A$. It suffices to consider
$|M(A)\cup M(B)|\ge6$. Apply (3) first with the two closures
in place of $G,R$, which can only decrease $|Z_0|$.
In this test $|Z_0|+|J|$ is computed as
$$
            |A\setminus M(B)|+|B\setminus M(A)|.
$$
Also $|Z_0|\ge |A|-|M(A)|$ by the order of the closures.
The test for an intersecting subfamily of a given size branches
on a triple having a disjoint neighbor. Either delete the triple
or retain it and remove its disjoint neighbors. Stop at the
required size bound or when there are no disjoint pairs.

## Finishing inside each pair

For each surviving pair recover all disjoint lists $G,R$ by
taking subfamilies of the closures with the prescribed
neighborhoods. Check (3) again. Enumerate supersets $Z$ of $Z_0$
outside $F$ up to $|Z|\le29-|J|+\alpha(J)$, and put $H=Z\cup F$.

Identify a side $S$ with its four triples. Call it eligible if
$$
               S\subseteq H,\qquad
               (S\cap G=\varnothing\ \text{or}\ S\cap R=\varnothing).
$$
The side opposite a doubled side must be eligible. Indeed the doubled
color is excluded on every grid of $S$, since any grid cell
misses one of the two indices of the double. For a triple
counted by $m$, a disjoint side witnessing $u\ge2$ must have
a double in the opposite color to the grid. Thus such a triple
lies in an eligible side. Even before enumerating $Z$, discard
lists where fewer than six triples of $F$ lie in sides avoiding
at least one of $G,R$.

For each $Z$ use the following upper bounds in the first line
of (1), trying each $0\le\delta\le29-h$.

* For $m$ use the size of $F$ inside the union of eligible sides.
* For $c$ count cuts with at least one eligible side.
* For $e$ count cuts with at least one side contained in $Z$.
  Indeed $u\ge3$ entails a double and both nonblue labels,
  so the opposite side is contained in $H$ and avoids $F$.

Next put
$$
 P^*=\{Q\in Z:\text{at most }\delta\text{ ineligible sides contain }Q\}.
$$
This contains $P$. If a side contains a triple with an entirely
blue grid, its opposite has $b=0$, since every index is absent
from some cell of the grid. If the side is ineligible the
opposite cannot be doubled, contributing one or more to
$\delta$. The five sides through a triple belong to different cuts.

Put $w=29-h-\delta-|J\setminus P^*|$. Discard $w<0$ by (1).
The triples of $L$ outside $P^*\cup J$ number at most $w$,
since each is charged in addition to $J\setminus P^*$.
Every side with $g=r=2$ excludes both colors from all grids on
its opposite side, which therefore lies entirely in $L$.
Consequently by (2) at least $5-w$ sides must be contained in
$Z$ with at most $w$ triples outside $P^*\cup J$.

## Replay

Compile [the checker](grids_complete.cpp) with
`c++ -std=c++20 -O3 -march=native grids_complete.cpp -o /tmp/grids_complete` and
run `leancap-run /tmp/grids_complete`. The eight points are bits
of a byte. Triples are indexed in increasing mask order, and
sets of triples use the low 56 bits of a word. In the analogous
order of four-sets the complementary pairs are at opposite
ends. The counts include the one-color cases, so the proof
does not use the small-size inverse in Grid-Neighborhoods.

| Stage | Count |
|---|---:|
| Distinct closures, including empty | 1,931,507 |
| Closure orbits | 231 |
| Pairs after closure tests | 59 |
| Original pairs before extending $Z_0$ | 429 |
| Choices of $Z$ | 23,156,853 |
| Choices allowing $m\ge6$ | 41,010 |
| Including $\delta$, passing the cut inequality | 658 |
| Also passing $w\ge0$ | 447 |
| Also allowing enough sides for (2) | 0 |

Thus $D\le89$ is impossible.
