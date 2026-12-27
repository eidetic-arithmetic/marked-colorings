# Repeated names on the two sides of a five-unit interval

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior) ·
[Full lists are impossible](Five-Full-Band.md#result)

## Result

Take the [actual marked setting](Opposite-Slices.md#two-distances).
Let the first distances for excesses three, four, five be
$r,q,t$. Put $m=n-t$. Suppose $2\le m<r$ and that
$$
                      2\le \lfloor t/2\rfloor,\qquad
                      \lceil t/2\rceil <q .
$$
On **any** shortest five-unit interval, call a name repeated
at an endpoint if it occurs in two different loss rows or in
two different gain columns of the first steps towards the other
endpoint. Then **each endpoint has at most three repeated
names in total**, including repetitions in both directions.

More precisely, at any choice $x$ of the interval at distances
at least two and less than $q$ from both endpoints, the union
of first changes towards $x$ on the two sides predicts all its
specified names with **at most one error in total**. Facing
$x$ with its opposite choice gives the bounds below on how
many of these names can be required twice. There is no
assumption of full point lists or minimization.

**If $t-q+1<r$, there are at most two repeated names on
each side.** All these hypotheses hold in particular for a
minimizing extension with $q+r=n$, by
[the threshold estimates](Five-Full-Band.md#result). At a
suitable rank the partial prediction is then exact.


## The partial prediction

Write $X=IK$, $Y=JK$ for the two ends and $Z=Y^c=IV$.
The block sizes are $t,t,m,m$ for $I,J,K,V$.
Let $D_i,G_j$ be the loss and gain lists on removing $i\in I$
and adding $j\in J$ at $X$, and $H_i,F_j$ those at $Z$.
At $Y$ the latter lists act in reverse. All changes are on
names distinguishing $X$ and $Y$, and the common list
sizes are $|D_i\cap H_i|,|G_j\cap F_j|\in\{s-1,s\}$
by [the endpoint bound](First-Five-Units.md#a-zero-on-the-exterior).
The equalized weight is $s$.

For $x$ a $t$-set of $I\cup J$ let $-x$ denote its complement
there. Suppress the fixed $K$ in the palette and distance
notation. Write
$$
             e_x=E(X,x),\qquad f_x=E(Y,x).
$$
The two distances in the hypothesis give $e_x,f_x\le3$.
The sum is five plus twice the number of names constant
between $X,Y$ that change at $x$. Hence all such names are
correct and $\{e_x,f_x\}=\{2,3\}$.

Put $A(x)=P(X)\triangle P(x)$ and
$$
 \begin{aligned}
 U(x)&=\bigcup_{i\in I-x}D_i\ \cup\ \bigcup_{j\in J\cap x}G_j,\\
 W(x)&=\bigcup_{i\in I\cap x}H_i\ \cup\ \bigcup_{j\in J-x}F_j .
 \end{aligned}
$$
The two unions are disjoint by the off-row and off-column
conditions. We claim
$$
       |U(x)\setminus A(x)|\le3-e_x,\qquad
       |W(x)\cap A(x)|\le3-f_x .                              \tag{1}
$$


For a first or second vertex $T$ on a shortest path from $X$
towards $x$, $g=E(X,T)\ge1$ by comparison with $Y$ below
distance $t$. At a second vertex **every change of every
first step on the way has occurred**. Indeed undoing one
would give excess at least $g-1+2>1$ on the last edge.
Thus we can capture any two specified members of $U(x)$
by a second vertex, choosing two departures and two arrivals
covering them. For $a=|A(T)\setminus A(x)|$ we have
$$
                        e_x-g+2a=E(T,x)\le3 .
$$
At $e_x=3$ use first steps, where $g=1$.
At $e_x=2$ use second vertices, where $g\le2$.
This gives the first assertion of (1), and reversal gives
the second. Their two right sides sum to one.

## Which names can split

Say a name splits at $X$ if it belongs to $U(x)\cap U(-x)$,
and at $Y$ if it belongs to $W(x)\cap W(-x)$. Write $a,b$
for these two counts and $g=E(x,-x)$. Since $m<r$ we
have $g\ge1$ by complementation. The sets $A(x),A(-x)$
have sizes summing to $2st+e_x+e_{-x}$, and their symmetric
difference has size $2st+g$. Thus (1) gives
$$
 \begin{aligned}
 a&\le |A(x)\cap A(-x)|+6-e_x-e_{-x}
        =6-\frac{e_x+e_{-x}+g}{2},\\
 b&\le 6-\frac{f_x+f_{-x}+g}{2}.
 \end{aligned}                                                \tag{2}
$$
In particular $a,b\le3$ and $a+b\le7-g$.


At $a=b=3$ both inequalities are equalities, $g=1$ and
$e_x+e_{-x}=5$. There is one error on each side, at
different choices and each on a split name. Every name
distinguishing $X,Y$ which does not split is read oppositely
at $x,-x$. Indeed equality in both union bounds says the
intersection $A(x)\cap A(-x)$ and the intersection of the
two complements inside $P(X)\triangle P(Y)$ consist only
of split names. The conclusion needs no pairing chosen
in advance between a short list and a replacement name.

## Splitting four prescribed repetitions

At each endpoint we can split any four prescribed repeated
names at once, if they exist, with $|x\cap J|=\lfloor t/2\rfloor$.
This contradicts (2).

Here are the details. By [centering](First-Five-Units.md#a-zero-on-the-exterior)
we may take $X,Z$ high, complementing both if needed. This
only interchanges losses and gains, and reverses point
membership. At either of these high starts all gain lists
have size $s$ and loss lists $s+1$. Remove from each its
common list. Its remaining part has size at most one for a
gain and one or two for a loss. Only these remaining parts
can carry repetitions, since a common list occurs at
the corresponding index on the other side and the changes
are disjoint across different indices.

In the gain direction distinct repeated names therefore
have disjoint sets of occurrences. To split each of the
prescribed names in this direction choose two of its
occurrences and put one in each half. This uses at most
$\lfloor t/2\rfloor$ points of each half and can be
completed to the desired sizes.


In the loss direction any two remaining parts meet.
Indeed two loss lists at the same start have
symmetric difference at most $2s+1$ by comparing
departures with a fixed arrival. Hence they meet, and
all common lists have already been separated.
If these one- or two-sets have a common name, that name
automatically splits and the other prescribed names have
disjoint occurrence sets. Use the same construction.
Otherwise they are the edges of a triangle, possibly with
repetitions. To see this take two distinct pairs meeting
at a point, then one avoiding it. Only those three pairs
can meet all three. In this last case every loss list
has short common part, so **all gain lists have full
common part** by the endpoint bound. There are at most
three repeated names in total already.

The two directions use separate point pools, so their
partitions can always be combined. This proves the result.

## Closer to the end there are at most two

Suppose $t-q+1<r$. Take
$$
        p=t-q+1\le |x\cap J|\le\min(r-1,q-1,t-2) .
$$
This is nonempty since $q\ge r+1$ and $t>q$. The two
distances are below $r$ and below $q$ respectively. Thus
$e_x=2$, $f_x=3$ and the excesses at $-x$ are reversed.

**There is no prediction error on either side.** Indeed
any first step from $X$ towards $x$ is still at distance
below $r$ from $x$. Undoing one change would require
excess at least $2-1+2=3$ there. The steps from $Y$
already have no undone change by (1). Reverse at $-x$.
Thus at each end every split name is an actual agreement,
and there are at most
$$
                  |A(x)\cap A(-x)|=(5-g)/2\le2
$$
on the $X$ side and just as many available agreements on
the $Y$ side.


Take rank $p$. In the case of a name common to every
loss row it splits automatically. Two further repeated
names, whether in losses or gains, can always be split
at this rank since $p,t-p\ge2$ and their remaining
occurrence sets are disjoint. In the triangle case,
for all three names to repeat we must have all three
edges. At least one edge repeats since $t\ge4$. Put
one copy on each side and split the other two edges
between them, one on each side. Thus three repeated
names would again all split, a contradiction.

Consequently **the loss rows always have a common name**
in this range. Indeed the only alternative was the triangle,
where each of its three names repeats. The common name at
each start is unique unless all its loss rows have identical
two-element remainders.

## A simultaneous extremum

If a partition at any rank in the preceding range splits
two names at each end, the two palettes have excess one
between them. All other names on which $X,Y$ differ are
then opposite. Moreover every first list reads its
nonrepeated names exactly at **both** vertices.
Indeed one of the two vertices is required to change each
such name and the other has the opposite value.
