# A three-bit syndrome on one matching

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The result

Give the $m$-sets of $2m$ points a binary antipodal coloring
of degree at most three in the point indicators, over
$\mathbb F_2$. Suppose on **one** matching cube the color is
$$
                 \ell(w)+\phi(Lw),                           \tag{1}
$$
where $\ell$ is affine, $L$ has three rows, and $\phi$ is
arbitrary. **There is a one-change geodesic to a complement.**
There is no bound on how many directions participate in the
cubic terms. Only the transversal values have to factor as in
(1). In fact if every column of $L$ is nonzero we can drop
the degree assumption off this cube, provided $L$ has rank
three and $\phi$ has degree three.

Here is the more general test, allowing quadratic interactions.
Write $y$ for the transversal bits with nonzero labels
$v_i\in\mathbb F_2^3$ and $x$ for any remaining bits. Use
$Ly=\sum_i v_i y_i$ with labels spanning the three-space.
Suppose on the cube the color is
$$
                    [Ly=0]+Q(y,x)                            \tag{2}
$$
for an arbitrary quadratic $Q$. Assume some
[projection](Cubic-Support.md#projecting-the-quadratic-directions-onto-any-specified-set)
of $x$ onto $y$, with one direction reserved, gives a color
of the form
$$
                H(y)=[Ly=s_*]+b^\top y+c.                   \tag{3}
$$
Then again there is a one-change geodesic. For this version
it suffices to assume quadraticity on all pair-count sections
when all $y$ pairs outside any two-dimensional label
subspace are fixed to singletons. That follows from (2) for
point cubics by the
[third difference test](Matching-Sections.md#a-cubic-test-and-parallel-classes).

For (1), if $L$ has rank below three or $\phi$ has degree
below three, the [quadratic theorem](Matching-Sections.md#the-theorem)
applies. Every cubic on three bits equals the indicator of
one point plus an affine function. Indeed in
$\prod_{i=1}^3(1+s_i+t_i)$ the three quadratic coefficients
are $1+s_i$ on the complementary pairs, so the point can be
chosen to match them. With the zero columns of (1) as $x$,
no cross terms occur and any projection gives (3).

There is also an intrinsic test for (3) in (2). Subtract
$[Ly=0]$ from the projected color and form the polar matrix
of the remaining quadratic. It must kill $\ker L$, and
this suffices, since the resulting alternating form then
descends to three bits. Subtracting a quadratic on those
bits with this polar form leaves an affine function, and the
previous observation applies.

## Closed walks on eight states

In (3), antipodality forces $L\mathbf1=0$. Otherwise the
complement difference of the indicator takes both values
by surjectivity. Thus $\sum_i b_i=1$. Call a direction
charged if $b_i=1$ and free otherwise. At the state
$s=Ly+s_*$, a flip of label $v$ moves to $s+v$. It changes
the color exactly when the charge bit differs from the
indicator that this edge touches zero.

For each nonzero label and each charge, set aside pairs of
equal occurrences until at most one is left. Write $C$ for
the remaining charged labels and $U$ for the remaining free
labels. Then $|C|$ is odd and the xor of $C$ equals that of
$U$. We use the following eight-state fact.

**Walk lemma.** From zero there is a closed walk using the
specified steps once each with exactly one change, except
when $C$ consists of all seven labels and $U$ is empty.

For an exact short proof, encode the nonzero vectors by
$1,\ldots,7$ in binary. The recursion below tries each
unused step as the next one and subtracts its cost from
the remaining budget. The xor condition ensures return to
zero, which is also checked at the empty list. This covers
all $64\cdot16=1024$ possibilities.

~~~python
from functools import lru_cache
from itertools import combinations
from functools import reduce
from operator import xor

labels = tuple(range(1, 8))
sets = [s for n in range(8) for s in combinations(labels, n)]

@lru_cache(None)
def walk(C, U, s=0, budget=1):
    if not (C or U):
        return s == budget == 0
    for charge, steps in enumerate((U, C)):
        for v in steps:
            cost = charge ^ int(s == 0 or s == v)
            if cost > budget:
                continue
            R = tuple(w for w in steps if w != v)
            if walk(R if charge else C, U if charge else R,
                    s ^ v, budget - cost):
                return True
    return False

bad = [(C, U) for C in sets if len(C) % 2 for U in sets
       if reduce(xor, C + U, 0) == 0 and not walk(C, U)]
assert bad == [(labels, ())]
~~~

On any such walk we can restore every pair set aside.
A charged pair goes out and back at zero. A free pair of
label $v$ goes out and back at a nonzero state different
from $v$. If only one nonzero state $u$ has been visited,
some set-aside pair has a label different from $u$ by
spanning. Insert it first, at zero if charged and at $u$
if free. This visits a second nonzero state. None of these
insertions adds a change. The initial state zero can be
realized by a choice of $y$ since $L$ is onto.

## The remaining case and the crossing

Fix the assignment sequence giving (3) and its reserved
direction $a$. Recall that the assignments have the form
$x_i=y_j+\delta_i$ for $j\ne a$, and each uses a square
of odd color sum so ordinary flips lift with the same
change count. At termination the restricted color is
$$
                K(y)+G(y_a,z),\qquad H(y)=K(y)+p y_a,
$$
where $z$ comprises the unassigned exterior bits and $G$
has constant complement difference $p$. **Every** choice
of the assignment constants works with this sequence and
gives (3) with the same $s_*$. Indeed varying them changes
only affine terms. If any choice passes the walk lemma,
lift the resulting ordinary path by the projection theorem.

We may therefore assume that for **every** choice, each
label has an odd number of charged directions and an even
number of free ones. For one choice of the constants
select a set $J$ of directions as follows.

* If $a$ is charged, take $a$ and a charged direction of
  any different label.
* If $a$ is free, take $a$ and two charged directions whose
  distinct labels sum to $v_a$.

In either case the labels in $J$ span a plane $P$ and the
charges sum to zero. Fix the remaining $y$ bits so that
the state lies outside $P$ for every choice on $J$. This
is possible by spanning. Fix the exterior bits assigned to
the remaining $y$ bits consistently with the chosen constants.

Take as a block the pairs in $J$, every exterior pair
assigned to them, and all unassigned $z$. On these pairs
**some** complementary transversals have equal colors.
Indeed start with the prescribed assignment constants and
complement on the block. The difference is precisely that
of $H$ across the $J$ diagonal, since $a,z$ are complemented
and contribute $p$ to the difference of $G$. The indicator
stays zero and the charges cancel. By quadraticity on the
sections of this block and the
[matching theorem](Matching-Sections.md#the-theorem) there is
a monochromatic geodesic in the block between some complementary
transversals.

Read off **new constants** on the assigned pairs in the block
at its terminal transversal. They are the same at its initial
transversal since the ends are complementary. Thus for the
new $H$ the charges on $J$ still sum to zero, as the diagonal
difference is zero. Write $S$ for the terminal state. Choose
a basis $A,B$ of $P$ so that for $|J|=2$ these are the two
selected labels, and for $|J|=3$ with two charges these
are the two charged labels. Then $A,B,S$ are a basis of
the three-space.

## Four suffixes

Write $D=A+B$, $E=S+A$, $F=S+B$, $G'=S+D$. The table gives
an order from $S$ for the remaining steps after identical
pairs are set aside. Underlined steps are free. All others
are charged.

| Size of $J$ | Charges consumed | Order |
|---:|---:|:---|
| 2 | 2 | $S,D,E,F,G'$ |
| 2 | 0 | $\underline A,E,A,\underline B,D,B,S,F,G'$ |
| 3 | 2 | $\underline D,G',D,E,F,S$ |
| 3 | 0 | $\underline A,\underline B,G',A,\underline D,B,D,E,F,S$ |

Indeed each label started with odd charged multiplicity and
even free multiplicity for the new constants. Removing the
directions in $J$ toggles just the parities shown. Each order
has one change, at the unique charged step missing zero.
Each visits zero and at least two nonzero states, so the
other pairs can be restored as before. These orders work at
the given terminal bits, since the change count depends
only on the state and the charges. Hold $z$ at its terminal
transversal and lift all remaining flips by the square
substitutions. They have the projected changes since $a$
has already been used. This completes the geodesic.

Finally, in the first assertion with all columns nonzero
there is no $x$. If the walk lemma leaves its exception,
take any two charged directions of distinct labels. Keep
the other choices fixed with the state outside their plane.
The four corners are checkerboard. One intermediate taking
both points of one pair and neither of the other is adjacent
to all four corners, so one diagonal admits a monochromatic
crossing. Use the first row of the table from its terminal
corner. This uses no assumption about any other colors.
