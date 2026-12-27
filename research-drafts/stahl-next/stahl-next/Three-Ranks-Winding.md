# Winding across three ranks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Empty readings and their leaves](Three-Ranks-Surplus.md) ·
[Two ranks](Next-Ranks-Winding.md)

## Result

In a minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances),
$$
                   q+r=n\quad\Longrightarrow\quad q\ge2r+3 .
$$
In particular $n\ge3r+3$ in this case.

By [the two ranks](Next-Ranks-Winding.md#result)
it suffices to exclude $q=2r+2$. Use the three
ranks and the states of
[the surplus reduction](Three-Ranks-Surplus.md#result).
Join choices by all exchanges within this band.
Write a reading by itself for the clean state.
Use $M_\eta$ for $PQ$ with an omission
$\eta\in N_i$ at a present point $i$, called
the mark. A static omission at $PQ$ will be
denoted by $D_c$. Call the following additional
middle states exceptional.

* A triple with an omission on a present
  list, written $LPQ-\eta$ or $RPQ-\eta$.
* Any state at offset two, thus a clean
  triple or $PQ$ with a surplus.

A point carrying a list error at an exceptional
state will again be called its mark.

By [one-sided freezing](Next-Ranks-Winding.md#keeping-just-the-losses-fixed)
we use two tests. If $g(x)=E(xK,-xK)\le1$,
call the names distinguishing the two starts
protected. These stay fixed at both starts
on a first exterior step $K\to T=K-u+v$ and
at the far end $V$. For a full step from high
to low (offset one to zero), the losses cannot
all be protected at both vertices. Locally,
on any simultaneous exterior step, **if the
low end takes a full step, the $s+1$ losses
cannot all persist**. Indeed the new offset
there is one, so that on the reverse internal
step the gain capacity is just $s$. This last
test also works with $s+1$ losses from an
offset-two start.

## Opposites of exceptional states

Use the labels
$$
 \begin{array}{c|c}
    P,PR,R & Q\\
    Q,LQ,L & P\\
    D_c & c
 \end{array}
$$
and no labels on $PQ,M_\eta$ or exceptional
states. The clean $R,L$ here are confined
respectively to the lower and upper ranks.
Distinct labels cannot be adjacent.

We claim **every opposite pair has at least
one label**, and opposite an exceptional state
the label is $P$ or $Q$. For two nonexceptional
states the first assertion follows as in
[the two ranks](Next-Ranks-Winding.md#labels).
An $M_\eta$ opposite a static omission is
impossible by the
[exterior gain comparison](Central-Orientation.md#opposite-choices).
An $M_\eta$ opposite $P$ has exactly the
[table of gain orders](Central-Orientation.md#opposite-choices)
there. All these tests use that the distance
to either endpoint after an exterior step
is at most $r+3<q$.

At an exceptional $x$, every neighbor on
an outer rank on an exchange avoiding its
possible mark must be some $M_\zeta$. Indeed
at offset two the gain capacity forces an
omission on the arrival. For an omitted
triple, its old mark must persist or the
omission must be on the arrival, as the
reading must change. Thus the opposite at
each such neighbor carries a label $P$ or
$Q$. Two exceptional choices cannot be
opposite, since we can avoid both marks.
Nor can $-x$ be a static omission, since
it would neighbor a different label.
An opposite $M_\theta$ is impossible by
negative excess or zero at a wrong offset.

Against $PQ$ the same test leaves only
a clean triple or $PQ$ with static surplus
at $x$, giving $g(x)=1$. Say the extra
present name is $b$, which is $L,R$ or
static. Choose an outer neighbor $y=x-h+l$
in the upper rank if $b=L$, in the lower
rank if $b=R$, and either for a static $b$.
It reads $M_\zeta$ with $\zeta\in N_l$.
The opposite $-y$ neighbors $PQ$, hence
reads $P$ or $Q$. Thus $g(y)=0$ and both
exterior steps are full.

The repeated gain at $yK$ is not $b$. At
an upper $y$ we have $l\in J$ and the excess
from $Y$ is three. The gain must be $R$
or $\zeta$, since every exterior cell must
hit a distinguishing name and we may avoid
the common rows and columns of the few
unprotected differences. At a lower $y$
it is $L$ or $\zeta$ instead. Now the losses
$N_h+b$ from $xK$ to $yK$ persist on some
exterior step, since they are protected at
$xK$, $N_h$ is protected at $yK$, and we
can avoid $b$ in the common gains. This
contradicts the local test, proving the claim.

## The two states that propagate together

Call a vertex special in either of these cases.

1. It reads $M_\eta$ opposite $P$, with the
   repeated gain order $(R,\eta)$ in that order
   of starts.
2. It reads $RPQ-\eta$ opposite $P$.

In both cases the mark $i$ lies in $J$. In
case 1 this follows from the gain table,
in case 2 from the leaf orientation.
Our aim is to show that every special vertex
has only special neighbors on retaining $i$,
and that a change of mark then places the new
omission on the arrival.

Write $y=x-h+l$ with $x$ special and $h\ne i$.
If $x$ has type 1 and neither $y$ nor $-y$
is exceptional, [the two-rank propagation
proof](Next-Ranks-Winding.md#the-exceptional-order-of-two-gains)
applies without change. Indeed $y$ can only
read $PQ$ or have an omission $M_\zeta$,
and $-y$ can only read $P$ or $PR$ since
it has a label and neighbors $P$. If one is
exceptional it must be $y$, since $y$ cannot
acquire a label with $i$ retained.

### From type 1 to an omitted triple

Suppose $y$ has a triple with omission $\zeta$.
The omission is unchanged or on $N_l$ by
the step bound. The opposite is $P$ or $PR$.
For $RPQ-\zeta$ it must be $P$, since against
$PR$ we would have zero at offset one. This
gives type 2.

For $LPQ-\zeta$ the losses from $yK$ to $xK$
are
$$
                  N_l+L
      \quad\text{or}\quad
                  (N_l-\zeta)+\eta+L
$$
according as $\zeta=\eta$ or $\zeta\ne\eta$.
They persist at $xK$ on an exterior step
outside the possible common column of $L$,
since $R$ is gained at $xK$ and $\eta$ at
$-xK$. If $-y$ reads $P$, the losses are
protected at $yK$, contradicting the local
test. If $-y$ reads $PR$, the losses $N_h+R$
from $-yK$ to $-xK$ persist at $-xK$ as well.
Now $g(y)=2$, and both loss sets are contained
in the distinguishing set $(U-\zeta)+L+Q+R$.
They are disjoint. The local test forces a
touch of the respective sets on the exterior
steps at $yK,-yK$. This is impossible in
different rows and columns by the
[two comparisons](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
at $g=2$.

### From type 1 to offset two

A step from $M_\eta$ retaining $i$ must gain
$\eta$ and the full arriving list to reach
offset two, using its entire gain capacity.
Thus it can only reach $PQ$ with a surplus
on $N_h$ (the departed point). Choose
$k\in I$ absent at $y$, different from $h$.
The choice
$$
                    w=y-l+k=x-h+k
$$
lies in the three ranks since $y$ is middle.
From $y$ the gain capacity requires an omission
$\xi$ on $N_k$. Therefore $w$ is $M_\xi$ or
$LPQ-\xi$. But $w$ also neighbors $x$ retaining
$i$. In the first case $-w$ has a label so is
not exceptional, and the nonexceptional rule
requires type 1, impossible with $k\in I$.
The second case was just excluded.

### From type 2

Let $x$ read $RPQ-\eta$ opposite $P$. Retaining
$i$ the next state can only be $M_\zeta$ or
$RPQ-\zeta$, with $\zeta=\eta$ or $\zeta\in N_l$.
Indeed a change to a clean triple would require
gaining both $\eta$ and a full arriving list,
above capacity, and so would an offset-two
surplus. The other alternatives follow from
the step bound.

If it is an omitted triple we again have
type 2. Otherwise $-y$ is $P$ or $PR$. The
losses on $xK\to yK$ are $N_h+R$, protected
at $xK$. If $-y$ reads $PR$, then $g(y)=1$
and they are protected at $yK$ too, contrary
to one-sided freezing. If $-y$ reads $P$,
$g(y)=0$ and $N_h$ is protected there. The
local test forces $R$ gained at $yK$ in every
cell. Thus $y$ has type 1, proving propagation.

## No special vertex

Every exchange on the three ranks belongs to
an antipodal cube inside them. Use two mixed
pairs and pair the remaining points within
pools. On an outer rank take the two mixed
pairs both chosen on the side of the larger
chosen pool. On the middle rank take one
each way. A specified cross-rank exchange
can be the first mixed pair and a specified
within-rank exchange can be reserved first
as a same-pool pair, since $r\ge5$.

Thus the [propagation test](Next-Ranks-Surplus.md#a-propagation-test-for-marked-choices)
applies, using present marks and departures.
Its exit count was within each such cube,
and the half retaining $i$ is connected by
same-pool exchanges and steps between ranks.
Special vertices contain no opposite pair.
If any existed they would occupy the entire
half containing $i$, with the same omission
$\eta$, while the other half reads $P$.
In particular on both outer ranks the
special choices have type 1.

Take a lower special $x$ and a same-rank
neighbor $y=x-i+l$. On $xK,yK$ there are
$2s$ differences $(N_i-\eta)+N_l+Q$, protected
at both. On an exterior step $xK$ gains $R$
and $yK$ gains $\eta$, each exclusively
since the two gain orders are prescribed
on the respective opposite pairs. Thus
$xT,yT$ have two further differences, a
contradiction. There are no special vertices.

## Choosing sides

Where $c$ is the only label on an opposite
pair, choose a side carrying that label. For
a static name it is unique and cannot switch
sides on an edge by the [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).
Indeed opposite a static state only the clean
reference is possible in this subgraph.

For $c=Q$ give first priority to $R$, then
$PR$, then $P$, breaking ties at $P$ by
the exterior gain $R$ as before. For $c=P$
use the reversal. We check that the chosen
side cannot switch along an edge within
this subgraph. Call a position ordinary here
if neither it nor its opposite is exceptional.

On edges between ordinary positions the
[two-rank proof](Next-Ranks-Winding.md#edges-meeting-the-added-pair)
applies using exclusion of type 1, except for
the added singleton $R$. A first side reading
$R$ can only move to $R$ or $PR$ on such
an edge. A switch of sides would thus require
$PR$ opposite $R$, impossible since the
opposite of a lower $R$ has upper rank and
cannot read $PR$.

Suppose $x$ is exceptional on the first side,
so the second side is chosen. Let $y$ neighbor
it in this subgraph, with first side chosen.
Then the move must involve the mark at $x$.
Indeed an omitted triple with mark retained
cannot reach a labeled state by the step
bound, and at offset two a move avoiding
a possible mark requires a new omission on
the arriving list.

There is a common neighbor $z$ of $x,y$
on an outer rank reached from $x$ without
moving its mark. Keep the other endpoint of
the exchange and replace the marked endpoint
by another point so the exchange crosses ranks.
This is possible also if $y$ itself is outer.
Then $z$ has a moving omission at $PQ$, and
$-z$ has a label, necessarily $Q$ by adjacency
to $-x$. So $z$ is ordinary with second side
chosen. If $y$ is ordinary this already
contradicts the ordinary edge rule at $z,y$.
Otherwise apply the same argument to $-y$
exceptional and $-z$ ordinary, obtaining the
contradiction on an ordinary edge. This
establishes the side choice.

## Middle squares

Use a middle antipodal cube paired entirely
within pools. Apply the
[plane map](Even-Central-Rank.md#winding-on-the-middle-product)
of the labels with these side choices. A
square with at most one distinct label on
each side lies in an open half-plane. Two
different labels on a side must occur at
opposite corners, and neither can be $PR$
or $LQ$ as those would require at least three
differences off the natural lists. Hence the
two corners are actual stable deletions.
All intermediates are high and can change
only distinguishing names by saturation
of both steps. In particular neither $L$
nor $R$ can occur at the intermediates, so
they read clean $PQ$.

As in [the earlier square argument](Next-Ranks-Winding.md#winding),
either the square retraces its segments or it
would have distinct stable deletions on the
opposite side too. The latter is impossible
by [the unused cell](Even-Central-Rank.md#a-square-with-alternating-deletions).
All cube loops thus have zero winding,
contradicting the odd winding along any path
to the opposite followed by its antipodal
image.
