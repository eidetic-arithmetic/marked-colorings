# Few short loss rows by exposing the arrivals in random order

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The first five units](First-Five-Units.md#a-zero-on-the-exterior) ·
[Repeated names](Three-Repeated-Names.md#result)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
write $r,q,t$ for the first three-, four- and five-unit
distances and put $m=n-t$. Suppose
$$
         2\le m,\qquad m+1<r,\qquad t>9m,\qquad
         \lceil t/2\rceil<q .
$$
Then **there are at most nine short common loss rows**
on any shortest five-unit interval, orienting the starts
$X=IK$, $Z=IV$ high, with $Y=JK=Z^c$.

We use the [endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior).
A short row has common list $A_i$ of size $s-1$ and two
additional losses on each side, with disjoint sets of extras
between the two sides. Assuming some row is short, all
common gain lists $B_j$ have size $s$. There are two
remaining names $Q,W$ in $P(Y)\setminus P(X)$ outside these
gain lists. We first prove that at most three rows can have
the same pair $L,\lambda$ of extra losses at $X$.

## Short initial paths

Put $p=m+1$. Take ordered departures in $I$ and ordered
arrivals in $J$ and let $x$ be a vertex after the first
$a$ exchanges, $1\le a\le p$. Write $e_x=E(X,x)$,
$f_x=E(x,Y)$. They satisfy
$$
             1\le e_x\le2,\qquad 3\le f_x\le4,\qquad
                         e_x+f_x=5 .
$$
Indeed $a<r$, $t-a<t$, and the sum is at least five
with the same parity. Only names distinguishing the
ends change.

If $e_x=2$, all first changes toward $x$ from $X$ have
occurred, since an undone first change requires excess
three at distance $a-1$. In particular all selected
$B$-lists are present. If $e_x=1$, all first changes
from $Y$ toward $x$ have occurred by $f_x=4$ and the
same test. All unselected $B$-lists are then absent.
Moreover at most one first prediction from $X$ fails
when $e_x=1$. Indeed a second vertex toward $x$ can
cover any two such predictions. It has them both
because undoing any change from the first step would
cost at least two on the next step, using the positive
prefix excess. Undoing both between the second vertex
and $x$ would now require excess at least $1-2+4=3$.

For any $x$ the number of gains from $X$ is
$$
                      sa+\frac{e_x+z(x)-1}{2},
$$
using the offset $z(x)=|P(x)|-sn-1$.

## A random path retaining both losses

Fix any $p$ ordered departures beginning with a row
having extras $L,\lambda$. Choose the $p$ arrivals
uniformly without replacement. We claim that the
probability either of these two losses is undone by the
end is at most
$$
                              \frac{2m}{t-m}.                    \tag{1}
$$

At the first restoration let $x$ be the vertex reached,
at rank $2\le a\le p$. Then $e_x=1$. Since a prediction
has failed, all the selected $B$-lists are present and
all the unselected ones absent. The gain count gives
$z(x)\ge0$ even.

At a fixed departure set the cases with $z(x)>0$
and this exact pattern on the $B$-lists form an independent
set among the $a$-subsets of arrivals. Indeed inserting
a new arrival on an edge between them would gain at
least $s$ names against a capacity of at most $s-1$.
By counting their disjoint lower shadows their
proportion is at most $1/(t-a+1)$.

If $z(x)=0$, the preceding vertex $w$ must have $e_w=2$
and the step to $x$ must be full, since it undoes a
change and ends at excess one. Hence $z(w)=1$.
The selected lists at $w$ are complete, and the gain
count allows just one further name. To gain one of
$L,\lambda$ and complete the newly selected $B$-list
at $x$ within the bound of $s$ gains, that further
name must belong to the newly selected list. Given
the prefix there is at most one such next arrival.
This costs another $1/(t-a+1)$. Summing proves (1).

## Four disjoint choices

Suppose four rows have the same extra losses $L,\lambda$.
Choose four disjoint ordered departure sets of size $p$,
each beginning with one of the four rows. Choose disjoint
arrival sets of size $p$ with orders, uniformly. This
is possible since $4p\le t$. Each marginal ordering
has the required law, and $8m/(t-m)<1$, so by (1) we can
retain both losses at all four final vertices.

At each such vertex with $e_x=2$, no name on an
unselected $B_j$ can be present. Indeed take a first
step $X-i+j$ with $i$ one of the four rows not in the
departure set. Its changes would share $L,\lambda$
and that name with the changes to $x$. This gives
excess at most $2+1-6=-3$ at distance $p+1>m$,
impossible since complementation gives excess at least
$-1$ at all distances greater than $m$.

In fact for each of the four fixed departure sets,
**no** arrival set of size $p$ can have a surplus on
an unselected $B$-list. For $e_x=1$ this was already
shown, and at $e_x=2$ the two losses in the preceding
argument are automatic. Thus at every vertex with
$e_x=2$ exchanging a selected and unselected arrival
loses at least $s$ names. It follows that $z(x)\ge0$,
so $z(x)\ge1$ by parity. The gain formula forces a
gain among $Q,W$.

Between any two of the four vertices the distance is
$2p>m$. At most one has excess one from $X$, since
two such vertices sharing both losses have mutual
excess at most $1+1-4=-2$. Among the other three two
must have a common gain among $Q,W$, again giving
mutual excess at most $2+2-6=-2$. This proves the
multiplicity bound. It applies likewise at $Z$ by
complementing the entire interval and exchanging ends.

## Counting names

The one- or two-element extra loss sets on each side
are pairwise intersecting, as in the
[repetition argument](Three-Repeated-Names.md#splitting-four-prescribed-repetitions).
If they have no common name they form a triangle, but
then the multiplicity bound gives $t\le9$. Thus they
have a common name. At most two other names can repeat
by the [three-name bound](Three-Repeated-Names.md#result),
and each repeats at most three times. If $a$ rows
are short, the extra losses therefore use at least
$1+a-4$ different names on each side. These two
collections are disjoint and fit into $a+3$ places
outside the common lists in $P(X)\setminus P(Y)$.
Hence $2(a-3)\le a+3$, giving $a\le9$.
