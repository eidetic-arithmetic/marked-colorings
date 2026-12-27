# A parity test on the balanced faces of a hypersimplex

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A splitting problem for paths

Use an ordered set of $2k$ points and an arbitrary binary coloring
$h$ of its $k$-sets. Put
$$
       h^*(X)=1+h(\bar X)
$$
over $\mathbb F_2$. For $i\ne j$ let $h_{ij}$ fix $i$ present and
$j$ absent, retaining the order on the other points. These are the
balanced faces two dimensions down in the hypersimplex, with the
single vertex at rank zero. For a binary function $B$ of colorings
one rank lower put
$$
                    D B(h)=\sum_{i\ne j} B(h_{ij}).
$$

The following linear system is sufficient for the
[one-change theorem](Cut-Paths.md#relation-to-instability-in-consensus)
at rank $m$. Seek functions $B_k$ on **all** ordered colorings of
ranks $0\le k\le m-2$ with $B_0(h)$ the color of the sole vertex and
$$
 \begin{aligned}
       B_k(h)+B_k(h^*)&=1+D B_{k-1}(h) &&(k\ge1),\\
       B_k(h)&=0 &&\text{if there is no all-one geodesic of length }k .
 \end{aligned}                                                     \tag{1}
$$
A geodesic uses distinct points in all its exchanges. The functions
can test different orders differently.

**The equations through rank $k$ imply the stronger
[odd-ground assertion](Odd-Paths.md#the-question-and-five-exchanges)
for one block at that rank.** Take any coloring of the $k$-sets
of $2k+1$ points and let $h_j$ omit point $j$. Then
$$
           \sum_j \big(B_k(h_j)+B_k(h_j^*)\big)=1.                 \tag{2}
$$
Indeed the constants on the right of (1) sum to one. The remaining
terms fix one point present and two absent. They cancel in pairs
by exchanging the two omissions, with identical inherited order.
Rank zero is immediate. A surviving bit gives a monochromatic
geodesic of length $k$.

In particular fix any two present points in rank $m$ and use (2)
with $k=m-2$ on the remaining $2m-2$ points after one arbitrary
omission. A monochromatic geodesic of that length suffices by
the cited path equivalence.

## The parity law on the full hypersimplex

On the faces of a fixed antipodal coloring of rank $m$, allow the
bits $B$ to depend on the whole face, including the fixed points.
The star operation exchanges the sets of fixed present and fixed
absent points. Suppose the first line of (1) holds below the top
and the bottom bits are the given coloring. Then
$$
                         D B_{m-1}=1
$$
at the top. Here the support condition is unnecessary.

First, $D$ commutes with star and $D^2=0$ since the two fixed
present and two fixed absent points can be introduced in four
orders. For any two splittings let $E_j$ be their difference at
rank $j$, with $E_0=0$. Inductively write
$$
                     E_j=T_j+T_j^*+D T_{j-1}
$$
starting with $T_0=0$ and dropping the last term at zero.
Indeed $E_j+D T_{j-1}$ is symmetric by (1) and the previous
identity. Every proper face is distinct from its opposite, so we
can split this symmetric bit separately on each pair. At the top
$D E_{m-1}=0$ since the two surviving terms agree there.

To evaluate the common answer, use the color of the odd positions
in the free order as the bit on each face. Then $D$ of the lower
bits is the sum of the colors on the odd and the even positions.
For the coefficient of a given set write its binary membership
word. We are inserting a one and a zero in the word
$(10)^{k-1}$, counting the marked insertions modulo two.
Insert the one first. Insertions beside any existing one cancel in
pairs, leaving only a terminal one. Now insert the zero. Only the
two outer insertions survive. This proves the formula, hence (1)
for these bits. At the top the two colors sum to one by antipodality.

## A dual test for the support condition

One can seek a purely combinatorial obstruction to (1) at any
finite cutoff. Include rank zero with the equation
$B_0(h)+B_0(h^*)=1$ and impose the support condition there.
The following are equivalent.

* The supported equations are inconsistent.
* There is an odd collection of ordered colorings up through the
  cutoff, each contributing its own coloring, its star and all its
  ordered one-in one-out restrictions. Every ordered coloring
  admitting an all-one full geodesic occurs an **even** number of
  times among the contributions, counting multiplicities.

Indeed after the forbidden variables are removed this is exactly
a sum of rows with zero left side and right side one. The converse
is binary elimination. Order is preserved in comparing terms, even
where multiple restrictions give the same coloring.

## A local choice that fails

A first splitting rule computes $a=1+D B_{k-1}$ and sets both
bits zero if $a=0$. Otherwise choose the first antipodal pair
supporting a monochromatic geodesic and read its color. Order pairs
by their lexicographically earlier endpoint. This is consistent
with star whenever the required pair exists. The same pair works
for the starred coloring by complementing the path and reversing
the colors.

At rank one the bit is the product of the two colors. At rank two
let $p_1,p_2,p_3$ be the parity sums of colors on the three
antipodal pairs. Then
$$
             a=1+p_1p_2+p_1p_3+p_2p_3
$$
since the edges of the octahedron are exactly the cross pairs.
When $a=1$ at least two antipodal pairs agree internally.
If they have different colors, choose the color of any vertex of
the remaining pair as the intermediate color. If they have the
same color, either pair supplies an intermediate for the other.
Thus the choice works here.

**The rule fails on ten points, even with just one equal-colored
antipodal pair.** For the coloring below no monochromatic geodesic
has length five. All needed lower choices exist and the ninety
rank-four bits sum to 24 over the integers. In fact 74 of those
faces have full geodesics in both colors. This example rules out
the particular rule and leaves (1) open.

~~~python
from functools import cache
from itertools import combinations, permutations

@cache
def layer(k):
    I = range(2*k)
    V = list(map(frozenset, combinations(I, k)))
    E = [[j for j, y in enumerate(V) if len(x-y) == 1] for x in V]
    F = [[t for t, x in enumerate(V) if i in x and j not in x]
         for i, j in permutations(I, 2)]
    return V, E, F

def paths(k, h):
    V, E, _ = layer(k)
    for i in range(len(V)//2):
        c = h[i]
        S = {i}
        for r in range(1, k+1):
            S = {j for u in S for j in E[u]
                 if h[j] == c and len(V[i]-V[j]) == r}
        if S:
            yield c

def faces(k, h):
    return [tuple(h[i] for i in f) for f in layer(k)[2]]

@cache
def bit(k, h):
    if k == 0:
        return h[0]
    if sum(bit(k-1, g) for g in faces(k, h)) % 2:
        return 0
    return next(paths(k, h))  # raises on a missing lower choice

word = 0x9014c40020088804016801e01480c97c16cfed7f87fe97fdfeeeffbffdcd7f7
h = tuple((word >> i) & 1 for i in range(252))
assert sum(x == y for x, y in zip(h, h[::-1])) == 2
assert not list(paths(5, h))
F = faces(5, h)
assert len(F) == 90 and sum(bit(4, g) for g in F) == 24
assert sum(len(set(paths(4, g))) == 2 for g in F) == 74
~~~
