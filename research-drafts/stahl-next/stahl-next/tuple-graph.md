# A bipartite graph on the palettes of triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [five marked points](five-palettes.md#theorem), of arbitrary
nonnegative weights totaling $W$, with $L$ the $W+1$ names on
the marks. Fix one further name $a$ and write $N=L\cup\{a\}$.

Take any family of ordinary triples $D$ such that the sites
inside $T\cup D$ use only $N$. A vertex is a **tuple**
$M(D)$ of the ten palettes $M_I(D)$ on $D+I$, one for each
marked pair $I=ij$. The entry sizes are $d_I=1+w_i+w_j$.
All occurrences of the same tuple give just one vertex.

Join the tuples at $D,E$ in either of the following situations.

* $D,E$ are disjoint.
* $D=G+x$, $E=F+x$ for disjoint pairs $G,F$ outside $x$.
  There are disjoint ordinary triples $C\supset G$, $B\supset F$
  **both avoiding $x$**, with $M(C),M(B)$ together using only
  $N$ and at most one extra name $b$.

**The resulting graph is bipartite.** The extra name may change
at every edge. In particular preferences at the tuples can be
made opposite even for the second kind of edge. The theorem alone
does not prescribe the parts of individual vertices.

It suffices to have the palettes at the indicated triples and
their pairs, with the usual sizes and disjointness on disjoint
sites. In fact at a pair $H$ of a triple of the family we only
need the complement $P_I(H)$ in $N$ of the palette on
$H+(T\setminus I)$. Its size is $d_I$. It satisfies
$$
 \begin{array}{ll}
 M_I(D)=P_I(H)&(D\text{ in the family avoiding }H),\\
 M_I(C)\subseteq P_I(H)\cup\{b\}&(C\text{ as above avoiding }H).
 \end{array}                                                     \tag{1}
$$
The same statements hold at $E,B$. In the second line, if $b$
is absent, equality with $P_I(H)$ holds.

## Compatibility

Call tuples $P,Q$ compatible when $P_I\cap Q_J$ is empty for
all disjoint marked pairs $I,J$. Every graph edge gives compatible
tuples. This is immediate at disjoint triples. In the second case,
$C$ avoids $E$ and $B$ avoids $D$. Suppose a name is in
$M_I(D)\cap M_J(E)$ with $I,J$ disjoint. Then $M_I(C)$ must
omit it by comparison with $E$. This forces $b\in M_I(C)$,
using (1) with $H=F$. Likewise $b\in M_J(B)$, a contradiction.

There is no closed walk of length five in the compatibility
relation on **any** tuples with these sizes on $N$. In particular
there are no loops or triangles, since a triangle can be extended
by backtracking. Indeed write the five successive tuples $P_t$
and take marked pairs $I_t$ in a pentagon with neighbors disjoint,
for instance $12,34,15,23,45$. Then the five entries $(P_t)_{I_t}$
are disjoint at consecutive positions, so use any one name at
most twice. But
$$
                \sum_t d_{I_t}=5+2W>2|N|.
$$

## Where five different tuples can occur

If two triples in the family are disjoint then there are only
[two different tuples](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples).
Thus we may suppose the family intersecting.

Suppose there are at least five different tuples. For any edge
witnessed by $D=G+x,E=F+x$, **every representative of every
third tuple lies in $A=G\cup F\cup\{x\}$**.

Indeed a representative $R$ of a third tuple meets both $G,F$
by (1). If outside $A$, it must be $R=\{g,f,z\}$ with $g\in G$,
$f\in F$, $z\notin A$. Write $\bar g,\bar f$ for the other points
of $G,F$. The pairs $gz,fz$ avoid $E,D$ respectively. The pairs
$x\bar g,x\bar f$ avoid $R$. Thus a representative of any fourth
tuple must meet **all four pairs**, as well as $G,F$. If it
contains $z$ this forces $\{z,\bar g,\bar f\}$. Otherwise it
forces $\{x,g,f\}$. These two triples are disjoint, so at most
one of them is present. There cannot be five tuples.

## Shortening three edges to one

Take a path on four successive vertices $P,Q,R,S$. Suppose
$Q,R$ each have only one representative in the family. Then
**$P,S$ are compatible**.

Write $D=G+x,E=F+x$ for the representatives of $Q,R$ and use
the witnesses $C,B$ for this middle edge. On the preceding edge
there is a pair of $D$ disjoint from a representative of $P$.
On the following edge there is a pair of $E$ disjoint from a
representative of $S$. Hence (1), since $B$ avoids $D$ and $C$
avoids $E$, gives
$$
 \begin{split}
          M_J(B)&\subseteq (P_J\cap R_J)\cup\{b\},\\
          M_I(C)&\subseteq (Q_I\cap S_I)\cup\{b\}.
 \end{split}
$$
For disjoint $I,J$ at least one of these two actual palettes
avoids $b$. If the first avoids $b$, then $P_J=R_J$ and use
compatibility of $R,S$. If the second avoids $b$, then
$Q_I=S_I$ and use compatibility of $P,Q$. In either case
$P_J\cap S_I=\varnothing$.

## Counting representatives

A simple odd cycle would have length at least seven. Choose
one of its edges. All representatives of the other vertices
lie in its five points $A$. Choose now an edge of the cycle
involving neither of its ends. The two witnessing triples for
that edge have union of size five, hence the same $A$. Applying
the preceding localization again places **all** representatives
of the cycle in $A$.

There are only ten triples in $A$, so the cycle has length seven
or nine. At length seven at least four vertices have a unique
representative, including two consecutive ones. Shorten the
three edges around those two vertices. At length nine at least
eight consecutive vertices have a unique representative. Shorten
two disjoint three-edge segments with such interiors. In either
case there is a closed walk of length five in the compatibility
relation, which is impossible. This proves the theorem.

## Opposite parts differ in every entry

In one connected component, if two vertices are in opposite
parts then **their entries differ at every marked pair**.

First suppose a walk of compatible tuples between them has
length one, three or five. Pad by backtracking to length five.
For any marked pair $I$ take a marked pentagon of disjointness
starting and ending at $I$. Read its six entries in order at
the successive tuples. If the two end entries are the same,
identifying them gives exactly the impossible five entries
from the [pentagon count](#compatibility).

Now take a shortest path in the graph. If its odd length
is at least seven, all representatives of its vertices lie
in the same five points. Indeed the argument using two edges
with disjoint ends in [counting representatives](#counting-representatives)
works unchanged on the path. At length seven at most two of the
eight vertices have multiple representatives. Thus among the six
interior vertices two consecutive ones have unique representatives.
At length nine every vertex has a unique representative, and a
longer path is impossible. [Shortening three edges](#shortening-three-edges-to-one)
once at length seven and twice on disjoint segments at length
nine gives the required walk of five compatible steps.

## Two fixed kinds of preference

On a [special tuple](five-bridges.md#a-decision-on-each-triple)
with five fixed groups of sizes $w_i$ and a label, every
compatible neighbor is special with the same groups and the
other label in $N$. Thus the preferences there can be retained.

If there is a triple $R$ in the family whose sites use only
$L$, then **on each edge** one tuple uses $a$ in every entry
and the other does not use $a$ at all. Indeed a triple meeting
$R$ in at most one point uses $a$ everywhere by (1) on a pair
of $R$. Compatibility then gives the assertion. If both $D,E$
meet $R$ in at least two points they must have the second kind
of edge and $R=\{x,g,f\}$ for $g\in G,f\in F$. The witnesses
$C,B$ avoid $xf,xg$ respectively. Every entry at either witness
therefore uses $a$ or $b$. At disjoint marked pairs the entries
use different ones. The bipartite graph with two copies of the
ten marked pairs and disjointness across copies is connected.
Indeed any two marked pairs sharing a point have a common
disjoint pair and these steps connect each copy. So one
witness uses $a$ throughout and avoids $b$ throughout. By (1)
its tuple is $M(D)$ or $M(E)$, proving the assertion also here.
