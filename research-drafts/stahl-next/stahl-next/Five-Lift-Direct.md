# Direct activity on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $X$ have size four and $Y$ be its complement. Suppose intersecting
families cover every five-set $S$ with demand $1+e(S)$ for arbitrary
nonnegative integral point weights. Assume the following profile
on restriction to $Y$.

* There are $h=e(X)$ absent names, four empty-core names called
  ordinary, and three names with four-point cores $R_1,R_2,R_3$.
  The first two rows meet at $d$ and the third is disjoint from
  both. Write $P$ for their eleven-point union.
* The remaining names have singleton cores. At $t\in P$ their
  number is $s_t=e_t-w_t$, with $w_t=1$ at $d$ and zero elsewhere.
  At every $v\in Y\setminus P$ their number is $1+e_v$.

If $X$ has an unmarked point, **this profile is impossible**.
The number of points in $Y\setminus P$ is arbitrary, and $s_d$
can be positive.

We prove directly all the activity needed in the
[signed-face argument](Five-Lift-Faces.md#the-comparison-signs).
The activity proof itself works even when all of $X$ is marked.
It uses neither a matching test nor the singleton theorem.

## What to activate

Let $K$ consist of the three row names and the $h$ absent names.
Call a set $T\subset P$ of size two to four active if for every
$I\subseteq X$ with $|T|+|I|=5$ the site $T\cup I$ uses at
least $1+e(I)$ names of $K$. To show activity it suffices to rule
out all singleton families with centers outside $T$ and all but
$w(T)$ ordinary names. Indeed the singleton supply on $T$ is at
most $e(T)-w(T)$.

Take a [clear face](Five-Lift-Faces.md#two-opposite-completions)
$(A,B)$ of sizes four and three, with all four ordinary names used
on **each** side. Write $J=P\setminus(A\cup B)$ and use
$$
               C_i=C(A+i),\qquad D_{ij}=C(B+i+j)
$$
for the ordinary palettes, with distinct indices in $J$. The
[palette count through (1)](Five-Lift-Faces.md#two-opposite-completions)
uses only the lower bound $1+w(S)$ on admissible sites of $P$,
those containing no row. It gives $d\notin A$, $|C_i|=1+w_i$,
and at least two indices $i$ with
$$
                       \left|\bigcup_{k\ne i} C_k\right|
                                   \ge 4-w(B+i).
$$
If $d\in B$ the $C_i$ are four distinct singletons. If $d\in J$
exactly one name occurs twice and the others occur once.

We show the following.

1. $A$, $B$, and $B+i$ for the indicated indices are active.
2. Every pair in $A$ or $B$ is active.
3. $A-u$ is active whenever $(A-u,B)$ is clear. At least one
   triple in $A$ is active even if none of these faces is clear.

## Centers outside a side

At every $A+k$ equality in the ordinary lower bound makes all
singleton families at its points compulsory. At $A+v$ for any
$v\in Y\setminus P$, no row fits and all four ordinary names
are excluded by the $D$-lists. Again all singleton families
at its points are compulsory. Thus all centers outside $B$
are excluded on any mixed site with trace contained in $B$.
The $C$-lists also exclude all ordinary names there. This
proves activity of $B$. At $B+i$ use just the $A+k$ with
$k\ne i$ and every $A+v$. This proves activity of the indicated
four-sets.

Now consider any mixed site with trace contained in $A$. All
ordinary names are excluded by the $D$-lists. If a singleton
family centered at $v\in Y\setminus P$ serves this site,
then $B+i+v$ needs $1+w(B+i)$ ordinary names for each $i$,
since it cannot use that family. It contains no row, as $B+i$
occurs in an admissible site. Each available ordinary name can
occur only at $i$ among the $C$-lists, by disjointness. The
total demand exceeds four.

A singleton family centered in $B$ would raise the ordinary
demand at every $D_{ij}$ by one. When $d\in B$ or $d\in J$,
respectively, take all pairs $ij$ or all pairs through $d$.
The two complementary $C$-lists must have union of size at most
one, forcing three identical singletons, impossible.

For a singleton family centered at $t\in J$, every $D_{tj}$
would need one extra ordinary name. When $d\in B$ or $t=d$
the same argument forces the other three $C$-lists identical.
Otherwise let $j,k$ be the two indices besides $t,d$. By
$D_{td}$ the singletons $C_j,C_k$ agree. By $D_{tj}$ their
name must occur also in $C_d$, impossible. Thus all centers
outside $A$ are excluded. This proves activity of $A$.

## Pairs by an odd cycle

For a pair $\{p,q\}$ in either side it remains to rule out
a singleton center $u$ in that side outside the pair. Arrange
$P$ on a cycle of length eleven with the consecutive path
$p,u,q$ and an adjacent pair in each row. To see this, take
the three disjoint private blocks of sizes three, three and four.
In each block without a path edge take two unused vertices
as an edge if possible. Otherwise the block has size three
and meets the path just in $p,q$. Join its remaining point to
$p$. The resulting paths can be completed to a cycle.

Take the eleven cyclic translates of the five-set of positions
$0,2,4,6,8$. All are admissible since they avoid adjacent pairs.
Consecutive translates are disjoint, so every ordinary name
occurs at most five times. The ordinary demand sums to at least
$11+5$ since $d$ occurs five times. But the five translates
through $u$ avoid $p,q$. If the singleton family at $u$ serves
the mixed site it cannot serve any of those five translates,
giving total ordinary demand at least $21>4\cdot5$. This proves
activity of all required pairs.

## Triples inside the four-set

Let $T=A-u$. The only remaining possible outside center is $u$.
Suppose such a family serves a mixed site on $T$. Write
$$
                   E_j=C(B+u+j),\qquad G_{ij}=C(T+i+j).
$$
Assume all the $E$-sites and all but at most one $G$-site are
admissible. The $E$-sites then need at least $2+w(B+j)$ ordinary
names, since the family at $u$ cannot serve them. Every admissible
$G_{ij}$ needs at least $1+w_i+w_j$ and avoids both complementary
$E$-lists.

We claim **one name occurs in every admissible $G_{ij}$**.
If $d\in B$, every two $E$-lists with admissible complementary
$G$-site must be the same triple. The comparison graph is a
complete graph on four vertices missing at most one edge, hence
connected. The name outside the triple is forced.

If $d\in J$, any two low $E$-lists, those at indices other than
$d$, with admissible complementary $G$-site must be the same
pair, as that $G$-site needs two names. These comparisons still
connect the three low indices. The pair lies in $E_d$, which is
a triple, by comparison with an admissible $G$-site at two low
indices. The fourth name must occur at every such admissible
site, and also at every admissible $G$-site through $d$ since
the latter needs two names outside the common pair.

The forced common name occurs in some $D_{kl}$. Hence the
complementary $G$-site must be inadmissible. In particular if
$(T,B)$ is clear, all these sites are admissible and $T$ is
active.

To obtain one active triple in all cases, note that **at most
one ordinary name can occur in just one $D$-list**. When $d\in B$
each name occurs in three. When $d\in J$ write $r$ for the
repeated name of the $C$-lists. If $c\ne r$ occurs at $C_i$,
choose the two $j$ for which exactly one of $C_i,C_j$ contains
$r$. In each case $D_{ij}$ can use only
$(C_i\cup C_j)\setminus\{r\}$, since $r$ occurs at a complementary
index. This set has size $1+w_i+w_j$, so $D_{ij}$ uses $c$.
Thus only $r$ can occur just once.

Choose $u$ in a row containing at least two points of $A$.
This is possible since $A$ has four points, all private.
If a name occurs in just one $D_{kl}$, give priority to a row
consisting of two points of $A$ and the two indices complementary
to $k,l$, if such a row exists. There is at most one since
two rows cannot share those indices. Choose $u$ among the points
of $A$ in that row.

Now every $E$-site is admissible. A contained row would have
to pass through $u$, since $B+j$ lies in an admissible site,
but the unique row through $u$ contains another point of $A$.
Any row contained in a $G$-site must use both added indices
and two points of $T$, since otherwise some $A+i$ contains
that row. At most one row has two points in $T$, since all
points of $T$ are private. Thus at most one $G$-site fails,
and by priority it cannot be the complement in the index set
of the unique $D$-list of any name. This contradicts the
forced common name. It proves activity of this $T$.

## Applying the comparisons

Here is where the triple statements suffice in the
[construction of the signs](Five-Lift-Faces.md#the-comparison-signs).
For opposite comparisons at sizes four and two, the fixed
four-set is $A$, which contains an active triple. At a clear
face of sizes three and three admitting opposite comparisons,
both triples are active by considering even one source above
it. They are $B$ and $A-u$ with $(A-u,B)$ clear. Thus all
intermediate edges of the comparison path still have an active
triple on each side. In particular the fixed four-set contains
one. At sizes three and two the triple is active because the
$\beta$ pointing toward the pair has to come from sizes three
and three. Every pair used for a list lies in a side of a
source of $\alpha$ and is active by the cycle argument.

With an unmarked first column the list bound is two. All column
and two-column counts in the comparison proof use just $|K|=3+h$
and the demands $1+e(I)$, so they apply to arbitrary remaining
weights. Use the [row cones and odd parity](Five-Lift-Faces.md#row-cones-and-private-pairs)
on $P$, then the [ordered-list projection](Five-Lift-Parity.md#keeping-the-ordered-lists)
with $H_0=\{R_1,R_2\}$. Each row family has at least two tips
on $Y$ since its core there has size four. The exceptional-pair
argument and twelve-entry calculation are unchanged. This proves
the theorem.
