# Charging active rows without private faces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The extension of the fourth weighted test

Partially color the five-sets of a twelve-point set $U$ with
three colors, different on disjoint sets. Write $M$ for the
misses and $H_C$ for the graph on the seven exterior points
of a miss $C$. Its pair $ij$ is labeled by the color on the
other five exterior points, and blank if that site is missed.
A row is active if $H_C$ has a rainbow triangle. Choose any
[closed set $G$ of private transitions](Winding-Deletion.md#the-bound-on-the-remaining-misses),
possibly empty. We allow other active rows, without requiring
any private face or a monochromatic six-set at those rows.

Keep the [common discarded color construction](Tricolor-Price.md#one-common-color-and-the-incidence-bits)
and the list there. At an ordinary pair (neither incident label
set is tricolored) with a direct entry, there are two choices.
If the direct bit disagrees with $j$ entries of a list of length
$\ell$, their costs are
$$
              j\qquad\text{and}\qquad \ell-j+\tfrac45 .
$$
The first keeps the direct bit, so the opposite colored site
has no flag. The second changes it, spending a mark on the
opposite colored site and paying for the resulting flag. The
mark is already included in $\ell-j$. Take the cheaper choice.
On blank or special pairs keep the ordinary majority rule.
Let $W(C)$ be the sum of these costs averaged over the common
discarded color. We can alternatively always keep the direct
bit, giving the possibly larger price $W_0(C)$.

Use $r(C)$ for the number of tricolored incident label sets and
$q(C)$ for the number of isolated vertices. Use $z(C),p(C)$
from the [singleton transfer](Tricolor-Price.md#averaging-and-the-row-calculation)
and $h(C)$ from the [exclusive flag estimate](Exclusive-Flags.md#which-rows-can-pay-for-a-flag).
Put
$$
 \Phi(C)=W(C)+\tfrac25 h(C)+\tfrac{17}{50}(z(C)-p(C))
              -r(C)-\tfrac14\binom{r(C)}2+\tfrac98 r(C)q(C).
$$
By the fourth [weighted cube inequality](Active-Ninety.md#one-cube-inequality),
either an odd private component supplies 90 misses or
$$
              21|M|+\sum_{C\in M\setminus G}\Phi(C)\ge2772.      \tag{1}
$$
The same assertion holds with $W_0$ in place of $W$. In particular
it suffices to bound $\Phi(C)$ by $6086/600$ outside $G$.

### Why the accounting still works

The [incidence equations](Winding-Deletion.md#the-incidence-test)
are imposed on colored sites. Erase only the components in
$G$, and use the [matching repair](Matching-Winding.md#repair-at-an-omitted-pair)
on every other row. That repair uses either bit at a retained
miss and pays one mark per disagreement. Its proof uses no
inactivity at these rows. The extra four fifths on changing
the direct bit pays for the actual flag with a colored endpoint.
After [removing flags at the full stars](Exclusive-Flags.md#which-rows-can-pay-for-a-flag)
any other flag has two original missed endpoints with ordinary
unused pairs. The strict majority computation applies to any
two un-erased endpoints, since it uses their incidence choices
and the split equations, without a restriction on their other
triangles. A tie can still be assigned to avoid the flag.
The proof for a flag opposite $G$ is the same as in the
exclusive flag estimate, because the erasure and monochromatic
extensions are used at the $G$ end only. Thus the remaining
flags cost at most two fifths at each endpoint counted by $h$.

The $p$ to $z$ transfer applies across all un-erased rows.
Two distinct doubletons at the ends of a blank pair force
opposite distinct singleton labels, or their specified virtual
versions. The target cannot belong to $G$: at an erased active
miss, the two extensions corresponding to a blank opposite
pair are nonblank monochrome of the same color. Hence the
transfer terms still sum to a nonnegative number outside $G$.

The [diameter-four restriction](Separated-Stars.md#distance-five-needs-an-isolated-vertex)
uses only blank transversals and the original incident labels.
A vertex with a tricolored incident label set cannot come from
$G$. Even when it comes from an un-erased active miss, the
isolated-endpoint count for a distance-five pair still applies.
The loss in the star and adjacency terms is at most
$9rq/8$ in each row. Averaging as in that proof with
$\beta=4/5$, star weight one and adjacency weight one quarter
now gives (1). Since $89(21+6086/600)<2772$, the stated
sufficiency follows.

## Erasing closed nonprivate collections

The collection $G$ in (1) can include the following active
rows in addition to a disjoint closed private collection.
Let $J$ be a collection on which every $C+t$ is nonblank and
monochrome with color $a_C(t)$. Require pairs of distinct
colors to be labeled in $H_C$. Use the states $(C,T)$ for
$C\in J$ and a triple $T=\{t_1,t_2,t_3\}$ of these colors,
and set $B=U\setminus(C\cup T)$. For $x\in C$ require the
following closure rules.

* If $B+x$ is colored $i$, the swapped miss $C-x+t_i$ is in $J$.
* If $B+x$ is missed, it lies in $J$ and every $C-x+t_i$ is
  colored.

All three $B+t_i$ have the indicated colors by disjointness.
The first rule gives a missed swap with its reverse witnesses.
In the second rule the colors of $C-x+t_i$ are $i$, so the
crossing has its reverse with the same representatives.
The signed faces $(C,B),(B,C)$ form a cycle by the
[two-completion proof for swaps and crossings](Closed-Swaps.md#a-cycle-of-actual-transitions).
The argument needs only the listed closure on this collection.

If this cycle has even interlacing parity, its rows can be
erased. Set $K_{C,D}=[a_C(i)\ne a_C(j)]$ for $C\in J$ and
unused pair $ij$ at any disjoint $D$, and zero elsewhere.
The signed chain from $KP^{\mathsf T}$ and its reversal is
the state cycle, because on the remaining triple the parity
of unequal pairs is the rainbow indicator. Thus $K+K^{\mathsf T}$
preserves both the matrix test and the odd alternating count.
The cancellation on colored sites is the same as in
[private erasure](Winding-Deletion.md#erasing-the-private-transitions),
using any colored facet of $C+i$ to choose its incidence bit.
Every blank opposite pair at a row in $J$ has equal ordinary
extension colors by the cross-label assumption. Consequently
the flag bound and the $p$ to $z$ transfer used in (1) apply
unchanged when $J$ is added to $G$.

If instead a component of the cycle is odd and its realized
swaps removing any fixed $x$ at a fixed $C$ use just one
color, the [closed swap product theorem](Closed-Swaps.md#using-the-parity)
gives 90. Therefore a closed collection with monochromatic
swaps can always be handled, even when every miss in the
collection lacks a private face. Even collections can also
be handled when some swaps mix colors.

## An elementary class of admissible active rows

Suppose $r=0$. Write $d$ for the number of blank pairs and
$\tau$ for the number of rainbow triangles. Then a row is
admissible if $1\le\tau\le3$ and $d+\tau\le4$, or if
$\tau=1$ and $d=4$.

Indeed at each vertex choose a virtual color absent from its
incident labels. On an edge of $H_C$ both virtual colors
avoid its label. Assign the comparison bit one when the two
virtual colors differ. On a triangle its sum is the rainbow
indicator of the label triangle. On each omitted pair, after
a constant shift, the direct and two-step comparison bits
agree with the incidence list. To see this, an ordinary
endpoint's function distinguishing the available two labels
can be written as its tournament comparison with the virtual
color, up to a constant. On an edge or at the middle of a
two-step path the two comparisons add to the color-change
indicator, because the edge labels both avoid the virtual
color at that vertex. In particular keeping the direct bit
costs exactly one per rainbow triangle at a labeled pair.

At a blank pair $ij$ let $k$ be the number of common labeled
neighbors and $b$ the minority size of the comparison list.
If two common neighbors $u,v$ have different entries and
$uv$ is labeled, at least one of $iuv,juv$ is rainbow by
adding the two triangular identities. If $uv$ is blank, it
is one of the remote blanks. A distinct disagreeing pair
uses a distinct remote blank or triangle, so
$$
                      b(k-b)\le d+k-6+\tau .                  \tag{2}
$$
Indeed at least $5-k$ blanks other than $ij$ are incident to
$i$ or $j$, and a rainbow triangle cannot contain both $i$ and
$j$. A positive minority would give $b(k-b)\ge k-1$, impossible
when $d+\tau\le4$. When $d+\tau=5$, minority two would require
$k\ge4$ and $2(k-2)\le k-1$, also impossible.

If $d\le4$, there is no isolated vertex. Distinct singleton
labels at two endpoints require a blank pair, so $z\le d$.
Thus $W_0\le3\tau$ in the first case and $W_0\le3+4$ in the
second. With $h\le d$ and $p\ge0$, the corresponding bounds
on $\Phi$ are $9+37/50$ and $7+4(37/50)$, both below
$6086/600$.

## The row check through three rainbow triangles

The [checker](active_row_prices.cpp) gives the following
classes where the weighted rule can exceed $6086/600$.
Here a dash means all numbers of blank pairs are admissible.
The columns list the exceptional values of $d$ at each
number $\tau$ of rainbow triangles.

| Special vertices $r$ | $\tau=1$ | $\tau=2$ | $\tau=3$ |
|---:|:---|:---|:---|
| 0 | 6–10 | 4–12 | 2–12 |
| 1 | 4–9 | 2–12 | 1–13 |
| 2 | 2–9 | 1–12, 15 | 0–12 |
| 3 | 1–4, 6 | 0–9, 11–12 | 0–9, 11 |
| 4 | — | 0–2, 6 | 0–4, 6–7 |
| 5–7 | — | — | — |

In particular, an ordinary active row with two rainbow
triangles and three blank pairs is admissible once the
weighted rule replaces forced direct choices. Its bound
changes from $6120/600$ to $30000/3000$.

For orders through six, the checker keeps one representative
under permutations of vertices and labels. At each order,
restore a vertex of minimum final degree and reject a row
as soon as it has more than three rainbow triangles. This
keeps $2,7,63,1856,231204$ representatives at orders two
through six. At order seven it keeps repetitions. The three
positive triangle counts give $39213914$, $54224370$, and
$54362801$ rows, respectively. All costs are integers after
scaling by 3000, including the four-fifths flag charge on
an ordinary labeled pair. Run from this directory.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native active_row_prices.cpp -o /tmp/active_rows
leancap-run /tmp/active_rows
~~~

Even the exceptional rows can be charged against an erased
collection. The maxima of $3000\Phi$ at one, two and three
rainbow triangles are $36630,45540,49430$. If $n_1,n_2,n_3$
count the un-erased active rows in the exceptional classes,
then (1) proves 90 whenever every un-erased active row has
at most three rainbow triangles and
$$
               6200n_1+15110n_2+19000n_3\le30430|G| .          \tag{4}
$$
This uses the entire unused row allowance at an erased miss
to pay for the excess above $6086/600$ on other rows.

### Six special vertices, and almost all five-special rows

With no restriction on the number of rainbow triangles,
every active row with at least six special vertices is
admissible. Five special vertices also suffice whenever
there are at least two blank pairs. The complete list of
exceptions at five special vertices is
$$
 (\tau,d)\in\{(6,0),(8,0),(9,0),(10,0),(10,1),(11,0),(11,1),
               (12,0),(12,1),(13,0)\}.
$$
The largest scaled scores $3000\Phi$ at $r=5,6,7$ are
$33500,11750,-15750$ respectively. Thus a row with six
special vertices has at least $18680/3000$ in spare row
allowance, more than the maximum excess of six of the
five-special exceptions.

To reproduce, permit every rainbow count and score only
the rows with at least four special vertices. At orders
two through six the isomorphism counts are $2,7,64,1908,268835$.
The active row counts with repetitions at $r=4,5,6,7$ are
$73912239,52848544,23011539,4613162$.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -march=native -DRAINBOW_LIMIT=35 -DMIN_SPECIAL=4 active_row_prices.cpp -o /tmp/active_many
leancap-run /tmp/active_many
~~~

## Choosing discarded colors by connected components

The discarded color can be optimized separately in each
component of the graph induced by the blank full-star
vertices of the current matching. Use these components
before the diameter-four deletion. A retained miss with
two special endpoints is an edge of this induced graph.
With one special endpoint it meets just its component.
Thus a retained row depends on at most one component's
choice. The colors on intermediate, nontransversal splits
still distinguish their retained facets independently.

For a component $J$ let $g_J(a)$ be the sum of its dependent
list costs if its common discarded color is $a$. It is an
integer. Ordinary pair decisions and their flag bounds do
not change. A uniform choice in each component gives exactly
the same expected list cost as the single common color.
Instead take a minimizing color in each component. Relative
to (1) this gives the additional credit
$$
     \frac{693}{8}\,\mathbb E\sum_J\left(
            \frac{g_J(1)+g_J(2)+g_J(3)}3-\min_a g_J(a)\right).
$$
The expectation is over the matching alone. In particular
every component whose three costs differ supplies at least
one third of a mark in its matching. Marking the discarded
facets still supplies an opposite incident mark at each full
star, regardless of the choices in other components.

## Cancellation across a rainbow swap

Use the direct rule and the original uniform common discarded color
for this refinement. Its special-endpoint credit and the preceding
minimum over colors are alternative estimates unless optimized jointly. Let $T$ be a
rainbow triangle in a row $C\notin G$, set
$B=U\setminus(C\cup T)$, and take $x\in C$. If $B+x$ is colored,
there is a unique $u\in T$ such that $B+u$ has the same color
as $B+x$. Set $E=C-x+u$ and $\{i,j\}=T\setminus\{u\}$.
The site $E$ is missed because $B+i,B+j,B+x$ are disjoint
from it and use all three colors. The same witnesses make
$\{i,j,x\}$ a rainbow triangle at $E$.

Suppose $ij$ is ordinary at $C$ and $E\notin G$. Count this as
one certified incidence at $C$. Conditional on retaining $C$
with omitted pair $ij$, the point $u$ is paired to $x$ with
probability one fifth. The relevant square has rows $C,E$ and
columns $B+i,B+j$. If $ij$ is ordinary at $E$, keeping the
direct bits means both missed rows have sum one from their
rainbow triangle. These sums cancel, so neither row needs to
pay for a marked column. This saves one fifth in $W_0(C)$.

If $i$ is special at $E$, the complementary tricolored
transversal is $B+x+j$. Its facet $B+j$ is marked whenever
the common discarded color is the color of $B+j$. The same
argument for $j$ special marks $B+i$ when its color is
discarded. The two colors differ, so this saves one fifteenth
per special endpoint of $E$ in $W_0(C)$. Each incidence refers
to a specific row and triangle, so the credits remove distinct
payments. On both un-erased rows use the direct rule on the
ordinary labeled pairs involved in a cancellation. The
special-endpoint credits here use uniform discarded colors.
With optimized choices use the actual column marks to
decide which of those payments can be omitted.

## A structural bound with the representatives fixed

Fix a triple $T$ and a bijection from its points to the
three colors. Put $V=U\setminus T$. Let $S$ be the set of
four-subsets $B$ of $V$ such that $B+t$ has the prescribed
color for every $t\in T$. Each $B\in S$ gives the distinct
active miss $V\setminus B$. Let $\partial S$ be the outer
neighborhood in the disjointness graph of the four-sets of
$V$. For $A\in\partial S$, a neighbor $B\in S$ ensures by
disjointness that any colored $A+t$ has the prescribed color.
Since $A\notin S$, at least one $A+t$ is missed. These missed
sites are distinct for different $A$, and none is contained
in $V$.

Write $P$ for those $A\in\partial S$ for which $V\setminus A$
is colored. Every $A\in\partial S\setminus P$ supplies a
further distinct miss contained in $V$. Hence
$$
                        |M|\ge |S|+2|\partial S|-|P| .          \tag{3}
$$
A point of $P$ corresponds to a rainbow swap from each adjacent
state in $S$, as in the previous section. In particular a
nonempty collection of states with fixed $T$ that has neither
such an outlet nor a missed extension on a crossing must be
all four-sets of $V$: it is closed under disjointness, and that
graph is connected. Two four-sets differing in one point have
a common disjoint four-set, so Johnson moves suffice for
connectedness. This gives 126 misses in that class without
privacy or a partition of the exterior points.

The same bound gives 90 whenever $|S|\ge69$, or whenever
$|S|\ge57$ and $P=\varnothing$. Indeed the open neighborhood
of $S$ is the four-shadow of its family of complementary
five-sets in $V$. By Kruskal–Katona, the shadow lower bounds
at sizes 57, 58, 65 and 69 are 74, 77, 86 and 90. These
follow by lowering the lower index of each term in the
binomial expansions
$$
\begin{aligned}
57&=\binom85+\binom44,&
58&=\binom85+\binom44+\binom33,\\
65&=\binom85+\binom54+\binom43,&
69&=\binom85+\binom54+\binom43+\binom32+\binom11 .
\end{aligned}
$$
For $|S|\ge69$, even $|S|+|\partial S|$ is at least the
shadow size. If there are no outlets, (3) is at least
twice the shadow size minus $|S|$. The bounds at 57, 58
and 65 respectively cover sizes 57, 58 through 64, and
65 through 68.

If every active row has ordinary endpoints and $G$ is empty,
we can also turn these bounds into price credits. Under
$|M|\le89$, (3) forces at least
$(|S|+2|\partial S|-89)_+$ outlets. Choose one adjacent state
in $S$ at each outlet. Choices at distinct outlets give
distinct certified incidences, since the original state and
the exchanged point recover the outlet. The credits also
add over different prescribed representative triples, since
each certified incidence has just one representative triple
and prescribed coloring. Thus a fixed triple with $s$ states
gives a credit of at least $(2f(s)-s-89)_+/5$ in (1), where
$f(s)$ is the Kruskal–Katona shadow bound.
