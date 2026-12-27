# Disjoint misses with a common point among the opposite misses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bounds

Partially color the five-sets of twelve points with three colors,
different on disjoint sites. Assume every six-set contains a
colored site. At a miss $C$ label each pair of points in its
seven-point complement by the color on the other five points
there, leaving the pair blank at another miss. Call $C$ active
when three points form a triangle with all three colors.
Assume every active miss has a private four-face, one extending
to no other miss.

**If each inactive miss has at most three disjoint misses,
there are at least 90 misses.** No degree restriction is imposed
on active misses. The inactive misses may share all their faces.

More generally suppose that for every inactive $C$ the misses
disjoint from $C$ have a common point $p_C$ outside $C$.
Call such a point a cone point. Equivalently, all six pairs
at $p_C$ are labeled. Three disjoint partners can erase at
most six of the seven vertices as possible cone points.

**If there are fewer than 90 misses**, there is then a graph
$R$ on the inactive misses with the following properties.

* Its edges join disjoint sets. Every order has an odd number
  of interlacing edges, with the two sets alternating on their
  ten points.
* Its adjacency matrix satisfies $P R P^{\mathsf T}=0$ modulo
  two, for the incidence matrix $P$ of four-faces versus misses,
  extending $R$ by zeros. Every endpoint belongs to a cycle of
  misses, meaning a family with even multiplicity at every
  four-face.
* At any vertex $C$, its neighbors are obtained by omitting
  a pair from the seven exterior points. These pairs run between
  two classes on the six exterior points other than $p_C$.
  In particular the degree is at most nine.
* An edge $C,D$ survives the simultaneous exchange of **any**
  cone points $p\in D$ of $C$ and $q\in C$ of $D$.

This gives 90 also when the four-face incidence columns of
the inactive misses are independent. The cone condition can
hold at arbitrarily many disjoint pairs in the argument below.

## Active misses already occur in private components

Choose a private face $A=C-x$ at each active miss $C$. Put
$a_t=c(A+t)$ for the seven exterior points. A rainbow triangle
at $C$ forces these labels to take all three colors. Conversely
for any transversal $t_1,t_2,t_3$ of these colors at $A$, the
five-set $D$ outside $A$ and the three representatives must
be missed. It is active by the three witnesses at $A$.
By the [private-face comparison](Private-Interlacing.md#the-theorem-in-every-rank)
its chosen face is $B=D-x$, and $B+t_i$ is colored $i$.
This uses privacy only at the two active misses.

In particular **all colored sites of $C+t$ have color $a_t$**,
using a transversal containing $t$ and the other two opposite
witnesses. Further, if $i,j$ are two exterior points of different
labels, the edge $ij$ at $C$ is labeled. Complete $i,j$ to a
transversal and use its third witness at $B$.

The reversible components on private faces therefore have the
[usual componentwise interlacing parity](Private-Interlacing.md#parity-within-one-component).
If any has odd parity, the
[signed-pair theorem](Signed-Pairs.md#the-result) already gives
90 misses. Each member supplies its own miss by restoring the
common spare $x$ in the component. Assume henceforth there are
fewer than 90 misses, so all these components have even parity.

## The charge at one end of a square

On each six-set and each larger set choose the color of a
contained site. At any miss $C$ put $a_t=c(C+t)$ using these
choices, consistent with the private labels above.
For distinct exterior points use
$$
       h_C(i,j,k)=[a_i,a_j,a_k\text{ are all different}],
$$
taking zero on repeated arguments. At an inactive miss this
vanishes whenever all three edges are labeled. Indeed the
color on an edge avoids both its endpoint labels, so three
different endpoint labels force a rainbow triangle.

For disjoint misses $C,D$ write $i,j$ for the two unused
points. Assign the bit
$$
   u_{C,D}=h_C(p_C,i,j)\quad(C\text{ inactive}),\qquad
   u_{C,D}=0\quad(C\text{ active}).
$$
Take zero for a colored $D$ as well. This matches the formula
at an inactive $C$ since both edges at the cone point are
labeled. For any triple $T$ outside an inactive $C$,
$$
       h_C(T)=\sum_{\{i,j\}\subset T}
                  u_{C,U\setminus(C\cup\{i,j\})}\pmod2,       \tag{1}
$$
where $U$ is the full ground. Indeed the rainbow bit on a
triple is the parity of its edges with labels 1 and 2 at
their endpoints. The four triple bits on four points sum to
zero. When $p_C$ is already in the triple only one term
is needed.

Use $b_t=c(D+t)$ at the opposite end. Define
$$
  \chi_{C,D}=[a_i=b_i,\ a_j=b_j,\ a_i\ne a_j],\qquad
  R_{C,D}=\chi_{C,D}+u_{C,D}+u_{D,C}\pmod2 .                    \tag{2}
$$
Other entries are zero. We first identify this graph by the
colors and then prove its parity and matrix identities.

## A color test for an edge

If $C$ is active, then $a_i=a_j$, so $\chi_{C,D}=0$.
If $D$ is inactive and $u_{D,C}=1$, put $q=p_D$.
The sites $C-q+i,C-q+j$ are colored since $q$ is a cone
at $D$. Their colors are respectively $b_i,b_j$, by avoiding
the colors of $D+q$ and of $D+j,D+i$, respectively.
This contradicts the common color at $C+i,C+j$.
Hence $R$ has only inactive endpoints.

For two inactive endpoints put $p=p_C$, $q=p_D$,
$z=a_p$, $w=b_q$. Write $e_t=c(C-q+t), g_t=c(D-p+t)$
for $t=i,j$. All four are colored by the cones. We claim
$$
    R_{C,D}=1\quad\Longleftrightarrow\quad
     z=w,\quad e_i=g_i,\quad e_j=g_j,\quad e_i\ne e_j .          \tag{3}
$$

In (2) we may replace $a_i,a_j$ by $e_i,e_j$ and
$b_i,b_j$ by $g_i,g_j$ in the following joint sense.
To see the exact identity, the complete three-color check
is included here. The only needed restrictions are that
$e_i,e_j$ avoid $w$, that $g_i,g_j$ avoid $z$, and that
the two sets of actual colors at $C+i,D+j$ are disjoint,
as are those at $C+j,D+i$.

~~~python
from itertools import product
for a,b,c,d,z,w,e,f,g,h in product(range(3), repeat=10):
    if w in (e,f) or z in (g,h):
        continue
    if ({a,e} & {d,h}) or ({b,f} & {c,g}):
        continue
    r = ((a == c and b == d and a != b)
         ^ (len({z,a,b}) == 3) ^ (len({w,c,d}) == 3))
    assert r == (z == w and e == g and f == h and e != f)
~~~

Thus for fixed $C$, omit pairs $ij$ on $U\setminus(C+p)$.
The six colors
$c(U\setminus(C\cup\{p,i\}))$ avoid $z$, and the two indexed
by $i,j$ are $g_j,g_i$. An edge of $R$ therefore requires
different colors on these two indices. This proves the
degree bound.

## What the square contributes

Use the [dual cells on three colors](Private-Interlacing.md#chains-on-three-colors)
over $\mathbb F_2$, with the chosen representatives on the
regular faces. The sole extra choices in dual dimensions
through two are the fillings of squares $(C,D)$ at two
disjoint misses. Their boundary follows
$$
    +a_i,\ +c(C+i+j),\ +a_j,\ -b_i,\ -c(D+i+j),\ -b_j,\ +a_i .
$$
Use the [two same-sign triangles](Private-Interlacing.md#the-square-at-two-disjoint-misses)
to shorten each two-step same-sign path to the direct edge.
This leaves the loop $+a_i,+a_j,-b_i,-b_j,+a_i$.
If $\chi=0$ it fills by mixed triangles alone, using a
diagonal with distinct underlying colors or cancelling the
loop if it retraces. If $\chi=1$ the loop is the equator
on two colors. Cone it to either sign of the third color.
Exactly one all-same-sign triangle is used, of the chosen sign.
One may always add the entire octahedral cycle, toggling
both same-sign coefficients.

It follows that relative to the shortening triangles the two
extra same-sign coefficients $v_{C,D},v_{D,C}$ satisfy
$v_{C,D}+v_{D,C}=\chi_{C,D}$. Make the choices equivariantly
under reversal. Put $W_{C,D}=v_{C,D}+u_{C,D}$, supported on
disjoint miss pairs. Then $W+W^{\mathsf T}=R$.

For a miss $C$ and an opposite four-set $B$, the incoming
two-chains at $(C,B)$ sum to either zero or the octahedral
cycle. By the [positive-triangle computation](Private-Interlacing.md#the-resulting-obstruction-at-a-miss)
its bit is
$$
          h_C(U\setminus(C\cup B))+\sum_{D\supset B} v_{C,D}.
$$
Indeed the shortening triangles cancel the same-sign paths
through the seven-set representatives. The three direct edges
remaining from those paths bound the positive triangle just
when their endpoint labels are distinct. At a colored $D$,
its color is avoided along the entire corresponding path.
This justifies using zero for that square.

By (1) the bit is therefore the private transition bit on
active misses, zero on inactive misses, **plus**
$(WP^{\mathsf T})_{C,B}$ in either case.

## The two global identities

The [alternating count](Private-Interlacing.md#counting-the-essential-components)
is odd. Regular faces contribute zero and the private
transitions together have even parity by our assumption.
For fixed $C,D$, sum the alternating indicator on
$(C,D-x)$ over $x\in D$ in any linear order without switches.
An alternating word of length ten allows exactly one suitable
end deletion. A nonalternating word has either zero or two
suitable negative deletions, by the
[word identity](rainbow-pairs.md#signed-faces-and-alternating-words).
Thus each ordered entry of $W$ contributes just when $C,D$
interlace. Pairing opposite entries proves the asserted odd
interlacing count for $R$ in every order.

The obstruction bits on signed faces of size nine form a
cycle. Indeed each chain on a face of size ten is counted
twice in the boundary at a face of size eight. The private
transitions form a cycle as well. With one point deleted on
the smaller side, the possible completions occur in pairs by
the repeated representative rule. With one deleted on the
larger side, deleting the spare gives the two directions of
one edge, and deleting another point gives the same paired
completions on the other side of the private edge.
Equivalently, suspend each signed private edge cycle by the
two signs of its spare.

At a pair of four-sets the remaining boundary is consequently
zero, which reads
$$
            P W P^{\mathsf T}+P W^{\mathsf T}P^{\mathsf T}
                  =P R P^{\mathsf T}=0 .                       \tag{4}
$$
Entries with overlapping four-sets are zero by disjointness.
This proves the matrix identity.

## The cycles forced by the matrix

For a fixed four-set $B$ the column $(RP^{\mathsf T})_{\cdot,B}$
is a cycle by (4). For any edge $C,D$, choose **any** cone
point $p$ of $C$. Taking $B=D-p$ makes this column contain
$C$, since the only potentially nonzero term extending $B$
in row $C$ is $D$. Thus every endpoint lies in a cycle made
up of endpoints.

For a cone point $q$ of $D$, evaluate (4) at $C-q,D-p$.
A missed extension of $C-q$ by either unused point would be
disjoint from $D$ but omit $q$. The same holds on the other
side with $p$. Thus the only terms are the original pair
and the pair exchanging $p,q$, proving the exchange assertion.
The exchanged endpoints have $q,p$ as cone points, since a
partner disjoint from $C-q+p$ and omitting $q$ would also be
disjoint from $C$ while omitting $p$.

There is a further description of the column at $B$. Put
$V=U\setminus B$ and write the column as a function on
triples $T$ of $V$ by taking $C=V\setminus T$. It sums to
zero on the four triples of each four-set by (4). For each
miss $B+x$ admitting a cone point $y$, join $x,y$ in an
auxiliary graph on $V$. Use all such choices. The function
vanishes on triples containing both ends of any such edge,
since $C$ would be disjoint from $B+x$ and omit $y$.
The equation on a four-set containing the edge therefore
makes the function invariant under exchanging its ends.

Consequently the function is constant under permutations within
each component, vanishes on triples using a component twice,
and any nonzero triple uses a component consisting entirely
of missed extensions. Indeed otherwise replace the three
choices by colored extensions, forcing zero in the defining
column. For the nonzero entry above $T=\{p,i,j\}$, both
$B+i,B+j$ are colored since $p$ is a cone point of $C$.
Thus the whole component of $p$ consists of missed extensions,
including every cone point $q$ of $D$.

## Three disjoint partners cannot suffice

Suppose that $R$ has maximum degree at most three. Write $m$
for its number of vertices and $e$ for its number of edges.
In a uniform circular order write $L$ for the number of
interlacing edges. The two sets in one edge interlace with
probability $2/\binom{10}5=1/126$. Thus
$$
                        126\le e\le 3m/2\le 133.               \tag{5}
$$

Conditional on one edge $C,D$ interlacing, if $C$ has degree
three, the chance of a second interlacing edge at $C$ is at
least $8/55$. To see this, the five circular gaps between
points of $C$ each have one point of $D$. Insert the two
other points in random order into the ten gaps of the
alternating word, then eleven after the first insertion.
If a second neighbor replaces only one point of $D$, its
new point enters the required gap with probability $1/5$.
If both other neighbors replace two points each, they both
use the same two new points. Each requires these to occupy
two prescribed gaps of $C$, and the prescriptions are distinct,
hence exclusive. Each has probability
$2\cdot2\cdot2/(10\cdot11)=4/55$.

At most $3m-2e\le15$ vertices have degree less than three,
so at most 15 edges have neither end of degree three.
Sum the conditional estimate over the other edges.
Since $L$ is odd, $L-1\ge(2/3)L$ when $L>1$. This gives
$$
          e-126=126\,\mathbb E(L-1)
                  \ge \tfrac23(e-15)\tfrac8{55}>7,
$$
contrary to (5). This proves the stated 90 bound. In
particular the degree hypothesis can be checked on the
graph (2) alone when the cone points exist.
