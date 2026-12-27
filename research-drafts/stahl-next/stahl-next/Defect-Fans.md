# A whole family of deficient exchanges near one clique

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Edge deficit](Edge-Deficit.md) · [Component tree](Local-Deficit.md#the-component-tree)

## The alternatives

Use the same [hypothetical saving](Local-Deficit.md#the-local-obstruction),
its equalized weights $s$ and complementary middle palettes.
Suppose
$$
                D(X,Y)\ge 2s d(X,Y)-1\qquad (d(X,Y)\le2).     \tag{1}
$$
Call an edge of length $2s-1$ a defect. Then **at least $n$
distinct defects** occur in the following configuration or
its complement. In particular there is a point used in at least
$\lceil n/2\rceil$ of them.

Take an $(n-1)$-set $A$ and distinct $i,j,k$ outside it. Write
$$
     X=A+i,\quad Z=A+j,\quad Y=A+k,
$$
and for $a\in A$ put
$$
      U_a=A-a+i+k,\quad V_a=A-a+i+j,\quad W_a=A-a+j+k .
$$
Here $X,Z$ have offset one, $Y$ has offset zero, and $ZY$
is a defect. One of the following two statements holds.

1. $XY$ is full (length $2s+1$). For **each** $a\in A$ at
   least one edge of the triangle $X,U_a,V_a$ is a defect.
2. $XY$ is a defect. For **each** $a\in A$ at least one of
   $XU_a,ZW_a$ is a defect.

In the second case at least $n+1$ defects all add the same
point $k$ from the high side. In the first case all the
indicated defects use $j$ or $k$. If the entire defect graph
has maximum degree one, the first case supplies at least
$n-1$ parallel defects exchanging $j$ with $k$, since at most
one triangle uses a defect at $X$.

Without hypothesis (1), the other possibilities include a
deficit of at least two on an edge or a pair at distance two.
All statements use excess over the sum of the weights on the
symmetric difference and therefore transfer back before
equalization.

## The offsets

Write $z(X)=|P(X)|-sn-1$. Use the loss and gain capacities
$s+z(X),s+1-z(X)$ from the
[local obstruction](Local-Deficit.md#the-local-obstruction).
Two incident edges corresponding to disjoint exchanges cannot
both be defects by (1). Hence in the array of $n$ departures
and $n$ arrivals, all defects at one vertex lie in one row
or one column.

Neighboring offsets have sum between $-1$ and $3$ by the
two capacities and (1). Each row and each column of neighbors
therefore contains at most one negative offset. Suppose the
center has offset at least two. Discard a single row or column
containing all incident defects. Each remaining neighbor has
offset at most zero, since along an edge with distance at least
$2s$ the sum of offsets is at most two. Take two remaining rows.
At least $n-3$ common columns have offset zero on both, so the
center has offset exactly two. Here $n\ge7$ by
[strict localization](Strict-Half.md).

Restrict to three such columns. As in
[the local offset test](Local-Deficit.md#only-two-offsets),
the two neighbors in each column use identical gains and their
loss sets have size $s+1$ with exactly one common name. Loss
sets in different rows and different columns are disjoint:
the two incident steps have length $2s$, so an overlap would
contradict (1). Each of the three loss sets in one row thus
omits the distinct common names of the other two columns,
yet is contained in a list of size at most $s+2$. This is
impossible. By complementation only offsets zero and one,
called low and high, remain.

## Losing a name along a high component

For each high $X$ let $M(X)$ be the set of names absent
throughout its closed neighborhood. It is nonempty, since
$sn+1$ names are absent at $X$ and each of the $n$ arrivals
can gain at most $s$ possible names. If this set were constant
on each high component, taking complements would give sets of
names present on the closed neighborhoods of the low components.
The [component tree contradiction](Edge-Deficit.md#propagating-the-whole-set-of-absent-names)
would apply. Thus some adjacent high $X=A+i,Z=A+j$ have a
name $c\in M(X)\setminus M(Z)$.

The name $c$ must be gained at some step from $Z$ adding
a point $k$ different from $i$ and departing from $A$, since
all other possibilities lead to neighbors of $X$. The step
to $Y=A+k$ omits that gain, so is a defect: a high-to-high
step or a full step uses its entire gain list of size $s$.
Thus $Y$ is low.

## A full edge to the low vertex

Suppose $XY$ is full. The gains at $X$ toward $Z,Y$ both
have size $s$ and meet in one name. To see this, remove
the shared palette $P(A)$. Its size is $s(n-1)+1$ by
the full step from $X$ losing $s+1$ names. The remaining
lists at $X,Z,Y$ have sizes $s+1,s+1,s$. The lists at
$X,Y$ are disjoint and those at $Z,Y$ meet in one name by
their distance $2s-1$. This proves the gain overlap.

Fix $a\in A$. Assume both $XU_a,XV_a$ are nondefects.
They use the two gain lists with this overlap. Both new
vertices cannot be high, since $XU_a$ and $XZ$ would then
have length $2s$ and a common gain on disjoint exchanges,
contrary to (1). Both cannot be low either, since then both
steps from $X$ would have identical full losses, giving
$D(U_a,V_a)=2s-2$. In the remaining case those losses
differ by just one name. Thus $D(U_a,V_a)=2s-1$ as claimed.

## Two defects to the low vertex

Suppose $XY$ is a defect. Fix $a\in A$ and write $U,V,W$
for the three associated vertices. Use the same letters
for vertices and their palettes in set operations on names.

Put $E_X=X\setminus Y$ and $E_Z=Z\setminus Y$, each of size
$s$. The step $X\to V$ is disjoint from the defective step
$X\to Y$. Hence the two steps have no common change, since
their total length is at most $4s$ and (1) holds. This in
particular implies $E_X\subseteq V$. Also the gain from $X$
to $V$ is precisely $Z\setminus X$, since both steps from
$X$ add $j$ and are nondefects. Consequently
$(Z\setminus X)\cap Y=\varnothing$. Thus $X$ and $Z$
contain the same portion of $Y$ by their equal distances to
it. It follows from $D(X,Z)=2s$ that $E_X,E_Z$ are disjoint.
By symmetry $V$ contains both.

Suppose neither $XU$ nor $ZW$ is a defect. The gain list of
size $s$ on the arrival $k$ at $X$ contains $Y\setminus X$
of size $s-1$. Thus $U$ contains one additional name $d$
outside $X\cup Y$. Likewise $W$ contains $c$ outside
$Z\cup Y$. These two names are distinct because $c$ is
absent at $U$. Also $c\notin X$.

The two steps $Y\to U,W$ are nondefects since both are
disjoint from at least one of $Y\to X,Z$. In detail
$Y\to U$ exchanges $a,i$ and avoids $k,j$, and $Y\to W$
exchanges $a,j$ and avoids $k,i$. Hence they both use the
same full loss list $L$ of size $s$ at the low vertex $Y$.
In particular $U,W$ contain $Y\setminus L$.

If $d$ were in $E_Z$, then $U$ would gain $d$ from $Y$,
while $Y\to Z$ also gains $d$. These steps use disjoint
moving points and their total length is at most $4s$ since
$Y\to Z$ is a defect. By (1) their changes are disjoint. This proves $d\notin Z$ in all
cases.

The common upper set $A-a+i+j+k$ contains $U,V,W$. Its
palette contains the disjoint union of $Y\setminus L$,
$E_X$, $E_Z$ and $\{c,d\}$. This has size
$sn+1-s+2s+2=sn+s+3$, above the allowed $s(n+1)+2$.
This proves the second alternative.
