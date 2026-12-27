# Omitting three sites over an ordinary triple

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge10$ ordinary points, a triple $Z$ among them, and
four marked points $1,2,3,4$ of arbitrary nonnegative integral
weights of sum $W$. **Omit the three five-sets**
$$
                          Z+1+j\qquad(j=2,3,4).
$$
On all remaining five-sets demand $1+e(S)$ names with disjoint
palettes at disjoint sites. The price is **$m-4+W$**.

Use the usual upper bound by stars and ordinary coloring.
Suppose $p+3+W$ names suffice with $p=m-8$. In the
[four-mark notation](four-marks.md#what-remains-to-fill)
only $M_{1j}(Z)$ are missing. We use column one first.

## Completing a tuple on an edge

The union bound for columns $1,j$ uses only $M_{kl}$ with
$\{k,l\}$ complementary to $\{1,j\}$. Thus the entire
[change-of-sign argument](four-signs.md#detecting-a-change)
is available, as is the comparison of the two constant $K_1$
lists at two triples with common list of size $p$.

For disjoint triples $A,B$ with $P(A)=P(B)=D'$ of size $p+1$
let $N$ consist of the names outside $D'$. On **this pair**
put
$$
          \widehat M_{1j}(A)=N\setminus M_{kl}(B)
                    \qquad(\{1,j,k,l\}=\{1,2,3,4\}).
$$
Use the reverse definition at $B$. These have the usual sizes
and agree with all existing entries, by disjointness and counting.
Use the actual entries for the other three columns of the tuple.
The following inclusions hold whenever $X$ avoids $B$:
$$
              (V_1(X)\cup V_j(X))\setminus D'
                               \subseteq\widehat M_{1j}(A).    \tag{1}
$$
Indeed the actual $M_{kl}(B)$ is disjoint from these columns.
These are the only inclusions needed in the
[tie calculation](four-signs.md#a-triple-and-a-pair) at two
pairs. For each fixed $A,B$ that proof makes the $\alpha$
comparison constant. There is no requirement that the completed
tuple at $Z$ be independent of its neighbor.

## A graph prescribing the signs

For each $D'$ make a graph on the triples with list $D'$.
Join disjoint triples exactly when both signs of $\alpha$
are available, so we need to introduce $\beta$ on the edge.
We must choose a sign consistently when one triple stays fixed.
Equivalently we must choose one side of each bipartite component
and point toward that side throughout the component.

On an edge avoiding $Z$ the actual tuples are complementary
in opposite entries, and distinct by the
[original equality test](four-signs.md#signs-at-two-triples).
Thus a component avoiding $Z$ has its two sides distinguished
by the tuples and we use the original comparison there.

In the component at $Z$, every neighbor has the same three
entries $M_{1j}$, determined by $M_{kl}(Z)$. No odd cycle is
possible. An odd cycle through $Z$ would give an odd path of
ordinary edges between neighbors. Their tuples would then be
complements in opposite entries. Since their $M_{1j}$ agree,
all six entries would agree, forcing equality also on the
first edge of the path. An odd cycle missing $Z$ is already
excluded. This proves bipartiteness. On the side **opposite
$Z$**, all three entries $M_{1j}$ are constant, by even paths
from the neighbors avoiding $Z$. Write $H_*$ for their
intersection.

Either orientation of this component works through the
[small-list fillings](four-signs.md#filling-the-signed-faces).
Indeed at a triple and pair the signs from two triples all agree
by construction. Thus opposite $\beta$ signs still require
a fixed four-set with opposite variation. The tie calculation
uses (1) as just checked.

The [local replacement](four-palettes.md#local-replacement-at-two-pairs)
works as well. To exclude equal lists of size $p+2$ at two
triples, both before and after replacement, use a split with
the pair of marks $kl$ on $Z$ if present and $1j$ opposite.
Every addition is present in all four columns of a four-set,
so both actual sites still avoid the enlarged lists. The only
constancy needed for $\beta$ on proper extensions keeps a
triple fixed. The distinguished-list argument and
[parity count](four-cores.md#two-kinds-of-boundary-at-size-two)
now apply. The orders in the remaining comparison will specify
the choice of side at $Z$.

## A single test for the exceptional component

Use [the final orders](four-marks.md#comparison-orders) with
the following choices. If $|O|=p+4$ and $P(Z)$ has size $p+1$,
there is at most one pair $G=O\setminus D$ of the kind in that
argument lying inside $O\setminus P(Z)$. Indeed the eligible
pairs are disjoint. If present, give this pair the **highest**
ordinary name. The other eligible pair, if any, can still have
the lowest.

For the component with edges at $Z$ define one test name $a_*$
in the following cases, taking $D'=P(Z)$.

* With $|O|=p+3$ take the lower name of $O\setminus D'$.
* With $|O|=p+4$ and the specified pair $G$, take the unique
  name of $O\setminus D'$ outside $G$.

Point toward the side of $Z$ if $a_*\in H_*$, and away otherwise.
Without a test name choose either side.

To verify this choice consider a [triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
extending (1) of that proof. Use its notation $E,b,J,A,B,D,D'$
and $R,L,a,c$. The [triangle argument](four-marks.md#a-triangle-and-a-further-pair)
still holds. After prescribing its path, add an edge inside
$Z+1$ to make the omitted sites unstable. At most four edges
were prescribed, fewer than the six in the [cut test](five.md#a-general-cycle-lemma)
for a four-set. Thus all steps through (4) of the comparison
are available, using (1) above for the inclusion
$$
                a\in R\subseteq\widehat H(B),\qquad
        \widehat H(B)=\bigcap_{j\ne1}\widehat M_{1j}(B).
$$

Suppose $\gamma$ points the wrong way. We need a $\beta$ at
$A,B$ pointing toward $B$. The original proof excludes this
for ordinary components. In the component at $Z$, (4) gives
$L$ by exchanging a name of $R$ for a higher ordinary name $z$
outside $D$, which is not the highest ordinary name. Thus
**$a=a_*$ and the displaced name is $a$**. With $p+3$ ordinary
names these are the only two possible names outside $D'$.
With $p+4$ names the third possibility is the highest ordinary
name, so cannot be displaced by $z$.

If $B$ is on the side opposite $Z$, then $a\in H_*$ by the
displayed inclusion. The chosen sign favors $A$. Otherwise
$A$ is on the side opposite $Z$, so is an ordinary triple with
actual $H(A)=H_*$. If $a\notin H_*$ the choice again favors
$A$. If $a\in H_*$ apply the proof of (5) of that comparison.
The avoidance of $a$ at $Y_0$ uses actual $M_{1k}(A)$, which
exist. The inclusions of $L,L_j$ use (1) above, valid even
at $B=Z$. We get $L\subseteq H(A)$ and $R\not\subseteq H(A)$,
impossible since $R\setminus L=\{a\}$.

Thus all required signs point toward $E$. The
[last replacement](four-marks.md#removing-the-signs-from-two-triples)
uses only the first-column variation and the $K_i$ and fills
the same cells. This proves the theorem.

## No four transversal pairs at a unit mark

In **any** saving for $1+e(S)$ on $n\ge14$ with weight
supported on five points, let $x$ be a unit mark. For each
color the intersection of its members missing $x$ has size
at most **three**, and such members exist.

Indeed suppose they all contain a four-set $R$ missing $x$.
Erase the color and the unit by [ordered repair](repair.md#exceptions-through-a-common-trace).
Only marked extensions of $R$ can remain in deficit. With at
least three marks in $R$ there is at most one such site, and
a point of $R$ of weight zero permits the last repair when
there are exactly three. This contradicts the [four-mark price](four-marks.md#theorem).
With two marks use [two whole omissions](two-omissions.md#theorem),
and with one mark use the theorem here. With none use
[the ordinary four-set result](virtual-foursets.md#no-four-ordinary-leaves-at-a-fifth-mark).

In particular if two colors at $x$ have all exceptions through
respective triples which meet, the triples must agree.
Otherwise [uncrossing](laminar.md#a-nesting-lemma-at-any-one-point)
would give a color all of whose exceptions contained their
union, of size at least four. This argument also rules out
an empty intersection of the two exception lists whenever
their union is intersecting.
