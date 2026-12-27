# Orienting single deletions on the middle product

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Single deletions](Central-Deletions.md) ·
[Singleton orientation](Singleton-Winding.md)

## Result

Use the [even boundary setting](Central-Deletions.md#result)
with $q=2r$, $n=3r$, and $r\ge5$ by the
[price through fourteen](Fourteen-Signs.md#the-theorem)
and earlier prices. Write $-x$ for the complement
of an internal choice $x$ in $I\cup J$. We use the
middle product of choices with $r$ points in each
pool, adjacent by exchanges within a pool.

Each choice $x$ is read at $xK$ relative to the
reference with natural lists $N_i$, residual pair
$PQ$ and fixed values elsewhere. There are three types.

* A high choice has the reference palette.
* A stable deletion $c$ deletes a single name
  $c$ outside the union $U$ of the internal lists.
  This is either $P,Q$ or a static name.
* A moving deletion $\eta$ deletes a single name
  $\eta\in N_i$ with $i\in x$. Call $i$ its mark.

These exhaust the possibilities by
[single deletions](Central-Deletions.md#result).
Only high choices have offset one, all deletions
having offset zero.

**At least one of $x,-x$ has a stable deletion.**
For any name $c$ consider the subgraph of choices
where $c$ is the only stable deletion appearing
on the two sides. On this subgraph we can mark
one of the two sides carrying $c$ so that

1. the marked choice is the same for $(x,-x)$
   and $(-x,x)$,
2. the choice of first or second side is constant
   along each edge.

## Opposite choices

Put $g(x)=E(xK,-xK)\ge0$ by complementation and
the bound three at distance $r$. If $g(x)\le1$
then on either side every exterior step replacing
$K$ by $T=K-u+v$ avoids all names distinguishing
$xK,-xK$, by the
[remaining-distance calculation](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
We call these names protected. If $g(x)=0$
the exterior interval $xK,xV$ has length $r$
and excess three. Both starts have offset zero
by [low exterior zeros](Low-Exterior-Zero.md#result),
and by [full lists](No-Short-Columns.md#result) and
[rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates)
the exterior changes at the two starts have
common losses $D_u$ and respective gains
$$
                       G_v+\alpha,\qquad G_v+\beta ,
$$
where the lists are disjoint of size $s$ and
the repeated extras are distinct from each
other and outside all the lists.

High opposite high is thus impossible. A moving
deletion opposite a high choice or a moving
deletion gives negative $g$ since opposite marks
are distinct. Stable deletions of the same name
on both sides give $g=0$ and must be clean
singletons by [matched exteriors](Matched-Exterior.md#result).
For the deletion $Q$ both read $P$, with repeated
gain extras $R,Q$ in some order. The deletion
$P$ uses the reversed rule under
$(I,L,P)\leftrightarrow(J,R,Q)$.

Suppose $x$ has a moving deletion $\eta\in N_i$
and $-x$ a stable deletion $c$. Then $g(x)=0$
and the protected set is
$$
                          (U-\eta)+c .
$$
Whenever a start has excess three to $X$ or $Y$,
each exterior step there must hit a name distinguishing
it from that endpoint. Indeed the distance increases
to $r+1<q$ and the exterior step is full. For sets
of at most three unprotected differences, this forces
the repeated gain to belong to the set, by avoiding
all their possible rows and columns in $D_u,G_v$.

If $c$ is static then $-xK$ has excess three to
both endpoints. Outside the protected set the
differences from $X$ are $L,Q$ and also $\eta$
if $i\in I$, and from $Y$ they are $R,P$ and
also $\eta$ if $i\in J$. These are disjoint,
impossible. Thus up to reversal $c=Q$, so $-x$
reads clean $P$. At $-xK$ the excess to $Y$ is
three, forcing the repeated gain $R$ or, only for
$i\in J$, $\eta$. At $xK$ use the endpoint
containing $i$, to which the excess is three.
We obtain the following possibilities, in order
$x,-x$.
$$
\begin{array}{c|c}
 i\in I &(L,R), (\eta,R)\\
 i\in J &(\eta,R), (R,\eta)
\end{array}                                                     \tag{1}
$$

## The last order in the table is impossible

Let $A$ consist of the choices $x$ giving the
last order $(R,\eta)$, with $x$ carrying the
moving deletion and $-x$ reading clean $P$.
We claim **every middle neighbor retaining the
mark belongs to $A$**.

Write $y=x-h+l$ with $h\ne i$. It cannot give a
stable deletion, since the step would require
$2s$ natural changes and two more. If it is
high or has a moving deletion, then $-y$ reads
clean $P$ since it must be stable and distinct
stable deletions cannot be adjacent.

If $y$ is high the step $xK,yK$ has full difference
$$
                         N_h\sqcup N_l\sqcup\{\eta\}.
$$
At $xK$ no exterior step touches it, since the
extra $\eta$ is on the other side. At $yK$
all these names are protected since $g(y)=1$
and $-y$ reads clean $P$. Therefore on every
step to $xT,yT$ all exterior changes must agree,
as the new vertices are adjacent. But $xK$ gains
$s+1$ names while $yK$ can gain only $s$.

If $y$ has the same moving deletion, the two
moving lists remain protected on both sides
of the exchange, and both exterior steps are
full. Their change sets agree since they have
symmetric difference at most one and equal
sizes. In particular the repeated gain at $yK$
is $R$, so $y\in A$.

A different moving deletion $\zeta$ must lie on
$N_l$ by the step bound. The $2s$ differences
$$
                 N_h\sqcup(N_l-\zeta)\sqcup\{\eta\}
$$
persist on the exterior step by protection
and the extra $\eta$ on the side $-x$. If $y$
does not belong to $A$, its extra is $\zeta$
or $L$, and $R$ is gained exclusively at $-yK$.
Thus $xT,yT$ differ additionally on $R$ and on
the extra at $yK$, choosing a column avoiding $L$
in the common gains at $x$ if needed. This is
impossible, proving the claim.

Now take a uniform middle choice and follow a
random shortest path to its opposite. Match
its chosen points uniformly to the unchosen
ones in each pool, then exchange these $2r$
pairs in uniform random order. Each directed
edge at each time is uniform by the symmetries
including pool interchange. Write $a$ for the
density of $A$. Every choice in $A$ has at
most $r$ outgoing edges leaving it, as only
the mark may depart. Hence the expected number
of exits from $A$ is at most
$$
                         2r a\,{r\over 2r^2}=a .
$$
Every path starting in $A$ exits, since $A$
contains no opposite pair. Equality forces
**all** $r$ departures of the mark at every
choice of $A$ to leave $A$.

Consequently no edge in $A$ can change the
moving deletion. A different one would be
on the arriving list and the reverse step
would remove its mark. Starting at any $x$
in $A$, connectedness of the half containing
$i$ therefore gives the same deletion $\eta$
throughout that half. On the other half every
choice reads clean $P$. Replace
$$
                           N_i\quad\text{by}\quad (N_i-\eta)+Q .
$$
The new lists now give membership throughout
the middle product and all remaining readings
are constant. This contradicts the
[connected propagation obstruction](Opposite-Slices.md#propagation-along-a-connected-set-of-choices).
Thus $A$ is empty.

## Choosing a side

If $c$ occurs on one side only, mark that side.
If it occurs on both, assume $c=Q$ by reversal
and mark the side with exterior gain extra $R$.
This respects internal opposition. We check
the edge condition.

For a static deletion the only other side
possible is high. Interchanging the two on
an edge is forbidden by the
[exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).
Take $c=Q$ for the remaining cases. We write
$P$ for the clean singleton.

If both ends of an edge have two copies of $P$,
the order agrees by [propagation](Matched-Exterior.md#propagation).
Suppose an edge goes from two copies with the
first marked to a first side high and second
side $P$. This is excluded by
[singleton orientation](Singleton-Winding.md#the-orientation-lemma).
If the new first side has moving deletion $\eta$
instead, write $y=x-h+l$ for the step on that side.
The deletion must be on $N_l$ since the step
also gains $Q$. The $2s$ differences
$$
                       N_h\sqcup(N_l-\eta)\sqcup\{Q\}
$$
persist on the exterior step. In fact the
extra at $xK$ is $R$ and that at $-xK$ is $Q$,
and all the indicated names are protected at
$yK$. But $xT,yT$ then differ also on $R$ and
on the extra $\eta$ or $L$ at $yK$ by (1) and
the exclusion of its last order. Here choose
a column avoiding $L$ in the common gains at
$x$ if necessary. This is impossible.

Finally suppose the ends both have just one
copy of $P$, on opposite sides. If both other
choices are high, use the exchange test again.
Otherwise arrange that $x$ has moving deletion
$\eta$, $-x$ reads $P$, $y=x-h+l$ reads $P$.
Necessarily $\eta\in N_h$.

* If $-y$ is high, the step from $-xK$ to
  $-yK$ is full with differences $N_l,N_h,Q$.
  They persist on an exterior step by choosing
  a column avoiding $\eta$ in the common gains
  at $x$, since the extra at $-xK$ is $R$ and
  $U+Q$ is protected at $-yK$. This would
  require identical exterior changes at $-xK$
  and $-yK$, impossible by the gain capacities.
* If $-y$ has a moving deletion $\theta$, it
  too belongs to $N_h$ by reversing the step
  on this side. Take an exterior column avoiding
  $\theta,L$ in the common gains at $y$. The
  $2s$ differences on the first side
  $$
                     (N_h-\eta)\sqcup N_l\sqcup\{Q\}
  $$
  persist at $xT,yT$ since at $yK$ the only
  possibly unprotected one is $\theta$, and the
  extra there is $R$. Again the new palettes
  differ also on $R$ and on the extra $\eta$
  or $L$ at $xK$. Indeed $\eta$ is protected
  at $yK$ unless equal to $\theta$, when the
  column choice applies. This is impossible.

This proves both assertions, with the reversed
rule for $c=P$.
