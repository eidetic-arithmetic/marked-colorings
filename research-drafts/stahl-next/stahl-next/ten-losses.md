# The exact price of one saving on a matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair the twelve points arbitrarily and retain the 192 five-sets
taking at most one point per pair. Give the points nonnegative
integer weights totaling $W$. With $W+3$ intersecting families,
the minimum total deficit against demand $1+e(S)$ on the retained
sets is **ten**, counting missing incidences with multiplicity.

For the upper bound use the [hexagon construction](hexagon.md#minimizing-at-alternate-vertices)
and $W$ stars. For the lower bound we give a finite proof in
integers. Run `leancap-run bash replay-ten-losses.sh`. The
[calculation](ten_losses.cpp) has no parameter depending on the
weights.

Consequently on **all** five-sets of twelve points the total
loss is at least **42**. A site survives a uniform pairing with
probability $192/792=8/33$. If a pair, triple or four-set is
prescribed and losses on its extensions are to be ignored, average
instead over matchings containing an edge of the prescription.

## Choosing the residual sign

Follow [the six-loss identity](six-losses.md#the-residual-sign)
at $R=9$. Here are the normalizations. An odd sign $f$ for
each color is positive on the endpoints of each of its edges of
the [six-cube](matching-cube.md#from-a-coloring-to-signs).
Write $H=\sum f-(2e-W)$ on full choices, and $h=\operatorname{sgn}H$.
The function $H$ is odd with odd integer values. Let
$$
 c(f)=8(I(f)-1), \quad j(H)=8\sum_i\|T_iH\|_1,\quad B=24+R.
$$
Here $I$ is total influence, $T_i$ averages over direction $i$
and norms use uniform measure. If at most $R$ incidences are lost,
[the cube budget](five-losses.md#the-cube-budget) gives
$$
       8\le j(h)\le j(H),\qquad j(H)+\sum c(f)\le B.
$$
In fact $j(h)=40-c(h)$ and $I(h)\le5$. The costs are nonnegative,
zero only for signed coordinates by the Walsh formula for influence.
If all costs vanish, $H$ is linear and
$j(H)\ge8\|\sum_i T_iH\|_1=40\|H\|_1\ge40$.

Use one vertex $x$ per antipodal pair, taking coordinate five
positive (coordinates start at zero). Put
$$
  Q=\tfrac{R}{8} P_3+\tfrac{16+R}{8} P_5,\quad q_F=256 QF,\quad
  u_x=32\big[B+(16-R)h(x)P_1h(x)\big],\quad
  t_x=(|H(x)|-1)/2.
$$
A dot denotes an unnormalized sum over representatives, so
$q_F\cdot G=8192\langle QF,G\rangle$.
Write $\alpha=1024\|P_1h\|_2^2$ and
$$
 E=2\sum_x u_x t_x+
       512\sum_{xy:\ h(x)\ne h(y)} |t_x-t_y|.
$$
In the second sum use one edge per antipodal pair with actual
adjacent ends. Then
$$
 1024 j(H)+q_h\cdot H=1024 B+(16-R)\alpha+E. \tag{1}
$$
Indeed $\sum_i T_i+Q$ is $B/8$ times the identity plus
$(16-R)P_1/8$ on odd functions. Pair with $h$ and on changing
edges add back the absolute averages, just as in the six-loss
identity. The [kernel bound](matching-cube.md#proof-of-the-residual-inequality)
gives $hP_1h\ge-3/2$ so $u_x>0$.

Among positive-cost signs in the coloring take one maximizing
$s/c$, with $s=q_h\cdot f-1024c$. Since $Q$ kills the subtracted
linear term, (1) and the budget give
$$
   \sum s\ge (16-R)\alpha+E,\qquad
   s\ge0,\quad c\le B-j(h),\quad
   (B-j(h))s\ge (16-R)\alpha c.                 \tag{2}
$$
The last three conditions are for the maximizing sign. These
tests determine the signs $h$ to consider.

## Enumerating the signs and magnitudes

The [two half-cube vectors](matching-cube.md#proof-of-the-sign-inequality)
$a,b$ here are the **sums** of $xf(x)$ over the sixteen even
and sixteen odd representatives. Thus
$$
 c=16-a\cdot b/16,\quad
 q_f(x)=32R f(x)-R(a+b)\cdot x+16(\textstyle\prod x_i)(a-b)\cdot x .
$$
For $h$ use its own vectors, giving $\alpha=|a+b|^2$.
In `Signs::targets` try the 37 even-half representatives under
permutations and even numbers of sign flips, with every odd half,
keeping $|a|\ge|b|$ since a single flip exchanges the halves.
These symmetries act on $h$ at the same time. The calculation
also checks $c\ge2$ for every positive cost and tabulates, for
each cost budget up to 25, the maximum possible sum of
$\sum_x|q_f(x)|$ with repetition and unused cost allowed.

For $2\le c\le25$ start at $h=\operatorname{sgn}q_f$ (positive
at zeros), using self-adjointness. Only 3249 initial signs give
nonnegative $s$. Flip any subset of the 32 entries at price
$2|q_f(x)|$ against $s$, including all choices at zeros.
Of 37,729,391 pairs, 5,183,445 pass (2), giving 4,425,198
different signs before the last normalization. For each orbit of $h$
under signed permutations keep the largest
$z=\lceil s/c\rceil$ from these pairs. The
[normalization](loss_orbits.hpp) moves the even half to its
representative, minimizes the odd half under its stabilizer,
and also tries exchanging the halves. There are **1273 orbits**.

Fix such an $h$ and put $A=1024+z$. For every color in any
putative solution with this sign, the gap
$$
 g(f)=A c(f)-q_h\cdot f
$$
is nonnegative. Indeed the maximizing sign for that solution
was tested above. For the whole collection,
$$
   \sum g(f)\le L(H):=A(B-j(H))-q_h\cdot H,\qquad
   L(H)=L(h)-z(j(H)-j(h))-E.                   \tag{3}
$$
Use `magnitude` to enumerate all nonnegative increments with
$2\sum u_xt_x\le L(h)$ in increasing order of vertex, allowing
repetition. Test $L(H)\ge0$ and $B-j(H)\ge2$ at each vector.
Continue through failures as both the boundary and $j(H)$ can
change in the next step.

## Matching the nonlinear part

Fix $H$. Signed coordinates can be ignored until the last step.
The positive-cost signs must satisfy
$$
  \sum c\le B-j(H),\qquad \sum g\le L(H),\qquad \sum q_f=q_H.
                                                        \tag{4}
$$
The last condition says exactly that $\sum f-H$ is linear, since
$Q$ has positive multipliers on both nonlinear levels. It also
allows the following test on any partial sum. The sum of absolute
entries of the remaining vector cannot exceed the tabulated
maximum for the remaining cost. Use this also on single terms.

To list individual signs, fix the even half, now with **all**
65,536 choices. For its vector $a$, use
$$
 16g=256A-16\sum_{\rm even} q_h(x)f(x)
            -\sum_{\rm odd}(16q_h(y)+A a\cdot y) f(y).
$$
Minimize by the signs of the odd coefficients, then flip arbitrary
subsets at twice the absolute coefficients up to $16L(H)$.
This is `columns`. The search needs only signs of nonnegative
gap but actually checks nonnegativity for every generated sign
of eligible cost.

In `prepare` order these terms by increasing $g/c$, breaking
ties by decreasing cost. Within each block of common $(c,g)$
order by a linear index modulo $2^{64}$ vanishing on all
coordinates. It is the dot product with a fixed vector after
applying $32(\mathrm{Id}-P_1)$ to $f$. Use the index to group
terms in one block, checking that every group has identical
$q_f$. Preserve every sign for the final test.

Use `walk` in nondecreasing group order with repetition. At each
prefix check the possibility of stopping, then use the index for
all ways of finishing with a single term. In both cases require
exact equality of the remaining vectors in (4). The other branches
have to leave at least two units of cost after the next term.
For a suffix of blocks with available cost $b$ and remaining gap
allowance $l$, the score still required is $Ab-l$. Use the
maximum possible sum of scores $Ac-g$ for that suffix at cost
at most $b$, obtained by omitting the first block or taking
one term and repeating the test with reduced cost. The same
test applies after committing to a block.

For speed, some early choices also use signed permutations fixing
$H$. Choose a solution whose sorted sequence of block numbers
and indices is lexicographically least. If a permutation preserving
all previous entries sends the next index to a smaller one,
sorting again can only improve the sequence. Thus `keep` may
omit that branch. It suffices to test one sign of the group,
since the differences are linear and stay linear after a signed
permutation. All comparisons of vectors and all tests of losses
are exact even if the index has collisions.

## Paying the directions

Restore all choices in the selected groups, with repetition.
Let $N$ count these signs. In direction $i$ let $S_i$ be the
total weight in the pair minus the number of omitted signed
coordinates in that direction. Thus $\sum_i S_i=N-3$.
On an edge $e$ in direction $i$ let $D_e$ count the selected
signs changing there. Form the 32 caps in this direction, two
per antipodal edge pair,
$$
             v=D_e-1\pm T_i H(e).
$$
The [opposite demands](five-losses.md#the-cube-budget) require
a loss of at least $(v-S_i)_+/2$ for each entry. The differences
are even, since before taking positive parts these are twice
the demand minus twice the number of available colors.

For completeness the parity holds for every sum passing (4).
Write $\sum f-H=\sum_i b_i x_i$. The coefficients $b_i$ are
integers by taking differences on edges, since the function has
constant parity. On an edge changing coordinate $i$, the parity
of $D_e$ is that of the half-difference of $\sum f$. The
half-difference of $H$ plus its half-sum is odd. Thus all caps
in direction $i$ are congruent to $b_i$ modulo two, and
$\sum b_i\equiv N-3\pmod2$ by evaluation at the all-positive point.

Allow arbitrary signed integers $S_i$ of these parities with the
specified total. Start each at its largest cap. If the total
is too large, lower entries by two until the total is correct.
There is no advantage to raising one above its maximum while
another is below. The price of lowering $S_i$ by two equals
the number of caps at least $S_i$. These prices are nondecreasing
on each of the six lists, so taking a cheapest next step each
time minimizes the loss. This is `losses`. The changes for the
sixteen edges of each direction are packed in four bits apiece.
There are at most twelve signs, so addition has no carries.

## Replay totals

| Stage | Count |
|---|---:|
| Targets with zero, one, two increments | 1273, 242, 4 |
| Targets with more increments | 0 |
| Individual columns before and after the norm test | 19,838,141 and 12,611,330 |
| Search nodes | 606,828,866 |
| Exact vector sums before restoring choices | 195,879 |
| Collections after restoring choices | 126,042,743 |
| Collections allowing at most nine losses | 0 |

For one choice per exact vector sum, `direct` also counts changes
on the 192 edges separately. It minimizes the loss by a second
method, tabulating the best total for each number of reductions
after each direction. A single direction cannot use more than
nine reductions at cost at most nine. These tests exclude the
putative saving and prove the theorem.

## Ignoring a pair or triple

Suppose every deficit is accounted for by $a$ individual sites
and $q$ groups of distinct extensions of a four-set, counting
repetitions between groups. Additionally allow arbitrary losses
through a fixed pair or triple. Put $b=4$ for general weights,
or $b=2$ for ordinary demand by [covering with squares](square-cover.md#theorem).
The corresponding expression in the last column must be at
least ten.

| Ignored trace | Site frequency at most | Four-set frequency at most | Necessary cost |
|---|---:|---:|---:|
| None | $8/33$ | $16/33$ | $(8a+16bq)/33$ |
| Pair | $8/21$ | $2/3$ | $8a/21+2bq/3$ |
| Triple | $8/27$ | $4/7$ | $8a/27+4bq/7$ |

Indeed use a uniform matching, prescribing first a uniform edge
in the ignored trace if present. A retained four-set has only four
retained extensions, one square. A $k$-set avoiding both ends of
the prescribed edge survives with probability
$p_k=2^k\binom5k/\binom{10}k$. Meeting exactly one end gives
$p_{k-1}$, and meeting both gives zero. For a triple meeting the
set in $r$ points this averages to
$(\binom{3-r}2p_k+r(3-r)p_{k-1})/3$.
In particular, away from a pair at least 27 individual losses
remain, and away from a triple at least 34.
