# Moving the shortened index of a four-unit interval

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full exterior lists](No-Short-Columns.md) ·
[Alternating shortages](Alternating-Shortages.md)

## Result and notation

Take a minimizing extension as in the
[three-unit theorem](No-Short-Columns.md#result)
with $q+r=n$. Let $X=IK,Y=JK$ be a shortest
four-unit interval with a short list. Orient
with endpoint offsets one and put the short list
on a departure $i\in I$ at $X$. Use $V$ for the
outside of $I\cup J\cup K$.

All $J$ lists $B_j$ are full. The two steps to
$$
                        X_j=X-i+j,\qquad Y_j=Y-j+i
$$
have losses and gains as follows.
$$
\begin{array}{c|cc}
     & \text{losses}&\text{gains}\\ \hline
 X   &A_i+L+P&B_j\\
 Y   &B_j+R&A_i+\psi
\end{array}
$$
Here $|A_i|=s-1$ and $L,P,\psi,R$ are four distinct
names, with $R$ the repeated loss extra at $Y$.
Indeed the full columns force the same extra at
$Y$ by comparing two first steps with the same
arrival, and the disjointness claims follow from
the [array calculation](Opposite-Slices.md#endpoint-lists-at-four-units).

The two starts $X_j,Y_j$ give a shortest
three-unit interval after complementing one
of them. Its [full exterior lists](No-Short-Columns.md#result)
are independent of $j$ by
[alternating shortages](Alternating-Shortages.md#result).
Write $D_u$ for the common losses on $u\in K$
and $G_v$ for the common gains on $v\in V$.
Write $\gamma,\delta$ for the two respective
gain extras. We prove the following.

1. $\delta=R$. Exactly one row $u_0$ has
   $\psi\in D_{u_0}$.
2. At $Y$, every step removing a point other
   than $u_0$ and adding $v\in V$ is full and
   loses $R$. The name $R$ is forced present
   at $Y-u_0$.
3. For every $u\ne u_0$, every $j\in J$ and
   every $v\in V$,
   $$
                     Z=X-i+j-u+v
   $$
   gives another shortest four-unit interval
   $Y,Z$. All the common lists for departures at
   $Y$ are full. Its available gain list $H_v$ at
   $Y$ is $G_v$, except for at most one $v$ where
   it replaces one name of $G_v$ by $\psi$.
   In particular for at least $r-1$ choices of
   $v$ the new common list on $v$ is full too.

## The extra at the second start

The names on which $X_j,Y_j$ agree are precisely
the names originally common to $X,Y$, together
with $L,P,\psi,R$. Of these four only $\psi$
is present. Thus all $D_u$ are contained in the
original common presences and $\psi$, and the
$G_v,\gamma,\delta$ partition the original common
absences together with $L,P,R$.

Suppose $\delta\ne R$. Choose any $v$ avoiding
$R$ in $G_v$, and any $u$ avoiding $\psi$ in
$D_u$. The two steps
$$
                    Y,\quad Y_j,\quad Y_j-u+v
$$
have disjoint changes. Thus every path through
this distance-two interval is full. In particular
all $j\to v$ and $u\to i,u\to v$ at $Y$ are full.
The losses on removing $u$ are contained in
$B_j\sqcup D_u+R$ for every $j$, so are exactly
$D_u+R$. Including all original internal steps
gives at least
$$
            q^2+q(r-1)+(r-1)r>n^2/2
$$
losses of $R$ at $Y$, using $q\ge2r-1,r\ge3$.

If $\psi\in D_u$ in a remaining row, take the same
$v$ and consider $M=Y-u+i$. If $M$ retains $R$,
the losses there from $Y$ lie in $D_u-\psi$.
Indeed $Y_j\to M$ removes $u$ and thus loses
only from $D_u$. Any loss from $Y$ not covered by
that list must lie in $B_j+R$ for every $j$.
But $E(Y,Y_j-u+v)=0$ since only $\psi$ repeats.
Thus $z(M)\le1$ by the $2s$ gains required
between endpoints of offset one. Hence $Y\to M$
has at most as many gains as losses, giving
excess at most $-2$, impossible. So $R$ is lost
somewhere on every departure, contradicting
minimization by the [complementary modification](Single-Restoration.md#minimizing-the-sum-of-distances).

## Producing the new intervals

We now have $\delta=R$. Take $u$ avoiding $\psi$
in $D_u$ and any $v$. The vertex $X_j$ has
excess three from $Y$. Of the names agreeing
at $X_j,Y_j$, its only differences from $Y$
are $\psi,R$. Thus $X_j\to Z$ hits neither
difference, and $E(Y,Z)=4$ at distance $q$.

All first steps from $Y$ towards $Z$ are full.
In particular for $u\to v$ the losses are
$D_u+R$. Indeed the available losses for $u$
at $Y$ have to be contained in $P(Y)\setminus P(Z)$
for every $j$, and the intersection of these
sets is $D_u+R$ by the displayed arrays. The
steps adding $v$ on all departures in $J$ are
full too by varying $j$. Thus excluding at most
one row we obtain at least
$$
                        q^2+qr+(r-1)r>n^2/2
$$
losses of $R$. Minimality forces the existence of
$u_0$ with $\psi\in D_{u_0}$ and $R$ present at
$Y-u_0$, as claimed.

The common lists for departures from $Y$ on this
new interval are $D_u$ and $B_k$ for $k\ne j$.
At $Z$ the reverse arrival $u$ gains $D_u$ on
returning to $X_j$. For $k\in J-j$,
$Z-j+k=X_k-u+v$ gains $B_k$ by independence of
the exterior arrays from $j$. These gains already
fill the respective capacities.

## The gain lists at the old endpoint

The gains $H_v$ at $Y$ lie in $P(Z)\setminus P(Y)$.
In particular $H_v$ avoids $A_i$. Compare instead
the vertex $Y-u+v$ with its neighbor $Y_j-u+v$.
The first loses $D_u+R$ and gains $H_v$ from $Y$.
The second loses $D_u\sqcup B_j$ and gains
$A_i\sqcup G_v+\psi$ from $Y$, since $R$ returns.
Thus on going from the first to the second, all of
$B_j$ is lost. At offset zero the loss capacity
is $s$, so $H_v\subseteq A_i\sqcup G_v+\psi$.
Consequently
$$
                        H_v\subseteq G_v+\psi .
$$
At $Z$ the reverse step removing $v$ and adding
$u$ loses $G_v+\gamma$. Thus the common list
at $v$ is short precisely if
$H_v=G_v-g_v+\psi$ for some $g_v\in G_v$.

Fix $u,j$ and $k\in J-j$. For each $v$ with
this shortage, the vertices
$$
                  Z-v+k=X-i+j-u+k,\qquad Y-k+v
$$
have excess zero and give a shortest three-unit
interval on complementing one endpoint. Their
common exterior includes $u_0$ and $i$ is outside
both. By the first part of this proof applied to
$Z,Y$ the gain extra at $Y-k+v$ is $R$.
On removing $u_0$ and adding $i$ the target is
$Y_k-u_0+v$. It has lost $D_{u_0}$ and gained
$G_v+R$ from $Y_k=Y-k+i$. Since $D_{u_0}$
contains $\psi$, comparison with $Y-k+v$ shows
that the gains on this step are exactly
$A_i+g_v+R$.

The common exterior gain list on adding $i$ is
therefore $A_i+g_v$. On the other side the
vertex $Z-v+k$ is independent of $v$, and its
available gains on adding $i$ have size $s+1$.
This alone allows two such $g_v$. But the other
gain extra is fixed as well, as we verify next.

Indeed for two such choices $v,v'$ take a
$t\in V\setminus\{v,v'\}$, possible since
$r\ge3$. Both $i,t$ are exterior arrivals
in the two new three-unit intervals. The
intersection of the available gain lists on
these two arrivals at the fixed start $Z-v+k$
is precisely the repeated extra there, since
the common lists are disjoint. It is independent
of the choice between $v,v'$. Removing it from
the available gains at $i$ gives
$A_i+g_v=A_i+g_{v'}$, impossible by disjointness
of $G_v,G_{v'}$.
