# From the density of a deficit to the next excess distance

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Many local deficits](Four-Unit-Copies.md#many-witnesses-of-the-deficit) ·
[Projecting a sparse support](Projected-Deficits.md#a-general-density-principle) ·
[Growing faces with arbitrary label count](Growing-Priorities.md#an-arbitrary-number-of-extra-labels)

## Fifth unit in a marked extension

Suppose a saving on $KG(2n,n-1)$ at demand $1+e(C)$ uses
$N=W+3$ labels, with nonnegative integral point weights of
sum $W$. For **any** monotone complementary extension let $t$
be the first distance of excess at least five over the weight
of the symmetric difference. Then
$$
                       \boxed{t\ll\sqrt{n\log(2nN)}}.            \tag{1}
$$
In particular $t=O(\sqrt{n\log(2n)})$ at polynomial total
weight and $t=o(n)$ if $\log(2+W)=o(n)$. The logarithm
uses only the original label count before any equalization.
The [fourth unit](Projected-Deficits.md#the-second-distance)
already has a bound independent of $W$. Whether that uniformity
extends to (1) remains open.

## The density estimate

On the $n$-cube give the axes nonnegative integral weights
$w_i$ and take $N=\sum_i w_i+\Delta$ complementary binary
labels, $\Delta\ge1$. Write $E$ for their Hamming distance
less the total weight of the moving axes. Fix $k\ge0$ integral
and let $t$ be the first distance of excess at least
$D=\Delta+k$. Assume that a fraction $\alpha>0$ of the
vertices $y$ have some $x$ with
$$
                         d(x,y)\le b,\qquad E(x,y)\le-k,
                     \qquad 0\le b\le n .                       \tag{2}
$$
Such a witness gives $E(x,-y)\ge D$, so $t$ exists.
Assume $b$ integral and put
$$
 G_b=\log\sum_{i=0}^b2^i\binom ni,\qquad
 H_D=\log\sum_{i=0}^{\min(D-1,N)}\binom Ni.
$$
Then
$$
                t\ll b+\sqrt{n\big(D+G_b+H_D+\log(1/\alpha)\big)}.
                                                                  \tag{3}
$$
In particular $H_D\le D\log(eN/D)$ for $D\le N$. There is
no edge hypothesis. We can take the witness directions to
vary arbitrarily across (2).

## One word per occupied fiber

Assume $t\ge2$ and $t>2b$. By subdivision at $t-1$ and
$E(x,-y)=\Delta-E(x,y)$ the absolute excess is $O(Dn/t)$.
Use [uniform assignment with the given weights](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem).
Keep at most $w_i$ names per axis and put all surpluses in
a separate list. Use the $N$-bit word consisting of retained
error indicators and actual readings on the separate list.
Mark the short axes and the owners of retained errors. Each
vertex marks at most $L=O(Dn/t)$ axes.

For a fixed pair of words and a set of moving axes, the excess
is given by the [exact formula](Projected-Deficits.md#a-small-coloring-for-every-omitted-error-simultaneously).
It is the separate distance minus the moving shortages, plus
one per error difference on a stationary axis and minus one
on a moving axis. In particular enlarging the set of moving
axes with the two words held fixed can only decrease excess.

For each $y$ counted by (2) record the set $I$ moving to one
chosen $x$ there, and its bits $y|_I$. Also record a color of
the word in a proper coloring of the graph joining different
binary words within distance $D-1$. Greedy coloring uses at
most $\exp(H_D)$ colors by the degree bound. Keep a largest
common part $B$. Its measure is at least
$\beta=\alpha\exp(-G_b-H_D)$.

Two vertices $y,y'\in B$ with identical words have distance
at most $n-t+b$. In fact every axis of $I$ still moves from
$x=y^I$ to $y'$ since $y|_I=y'|_I$. Thus
$E(x,y')\le E(x,y)\le-k$, so $d(x,y')\le n-t$ by
complementation. Use the triangle inequality.

Apply the [general density principle](Projected-Deficits.md#a-general-density-principle)
with $a=t-b$. For each deleted set of axes of size at most
$a/4$, take the projection of the vertices of $B$ marking
none of those axes. Over any occupied fiber the witnesses
differ on unmarked axes only. Their word distance equals
the excess and is at most $D-1$. By the coloring **all words
in one fiber are identical**. Use this word as identifier,
rank one, and retain a single clean witness. Each identifier
class has projected diameter at most $n-a$ by the preceding
paragraph, and the witness preserves the identifier at the
next deletion unless hit. The principle now gives
$$
             t/2\le a\ll L+\sqrt{n\log(2/\beta)} .
$$
Substituting $L=O(Dn/t)$ gives (3).

## Passage to the fifth unit

Use the [polynomial density of two-unit deficits](Four-Unit-Copies.md#many-witnesses-of-the-deficit)
in an actual extension. Equalization does not change the
excess. On a matching cube supplied there, give each axis the
sum of the two original point weights. The original $N$ labels
are complementary, and (2) holds for $b=k=2$ with
$\alpha\ge n^{-O(1)}$. Now $D=5$, $G_b=O(\log(2n))$ and
$H_D=O(\log(2N))$. The first distance on the whole middle
layer is at most the one on this cube, proving (1).
