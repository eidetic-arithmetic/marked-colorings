# A single outer mark controls the whole band

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Empty rows](Empty-Rows.md) ·
[Two outer marks](Two-Outer-Marks.md)

## Result

Take the [setting of empty rows](Empty-Rows.md#result)
with $q+r=n$. There is no restriction on
$t=q-2r$ beyond $t\ge3$. Suppose there
is a mobile empty on an outer rank.
Then there is one point $i$ with the
following properties.

1. On that rank precisely the choices missing
   $i$ are mobile empties. They have the
   same surplus on $N_i$.
2. Every empty reading in the band is mobile
   and marked at $i$, though its surplus
   name need not be assumed the same.
3. Every leaf in the sense of
   [empty rows](Empty-Rows.md#result)
   also misses $i$. On the entire half
   containing $i$ there are no empty
   readings or leaves. On the entire
   half missing $i$ every other state
   is an ordinary clean singleton or pair.
4. A leaf on a point other than $i$ cannot
   lose its reading name on **any** internal
   step in the band, provided it can insert
   $i$ on the same departure.

Here $N_j$ are the natural lists. We use $X=IK$
and $Y=JK$ with readings $LP,RQ$. A surplus
on a missing point of $I$ allows the leaf
$R$, one on a missing point of $J$ the
leaf $L$.

## The distance between moving surpluses

If $x,y$ have mobile empties with each
one's mark present at the other choice,
then
$$
                              d(x,y)<r .
$$
Indeed both errors save a natural change,
giving $E(xK,yK)=-2$. At distance at least
$r$ this would give excess five after
complementation at distance at most $q$,
impossible by the first four-unit distance
and the edge bound. The same argument
against a leaf instead of the second empty
gives $d(x,y)\le r$, since there is one
reading difference. These two tests apply
also within the band away from its boundary.

## Exactly one outer mark

Say the outer rank is the lower. Let $D$
be all its marks. If any choice on this
rank is not mobile, it contains all of
$D$ by the [outer mark rule](Three-Ranks-Surplus.md#the-available-states).
In particular $|D\cap J|\le r$. If there
were two or more marks we could choose
two lower choices as follows.

* Take disjoint selected $r$-sets in $J$
  covering $D\cap J$.
* Take disjoint missing $r$-sets in $I$.

We can make each choice miss a mark. With
two $J$ marks split them between the two
selected sets, with two $I$ marks put one
in each missing set, and with one of each
let the choice selecting the $J$ mark
miss the $I$ mark. The two choices are
therefore both mobile and their marks
are present at the other choice.
But their distance is $2r$, impossible.

Suppose instead that the entire lower rank
is mobile. Take $x$ with mark $i$. Call
a departure $h$ active if some replacement
of $h$ within its pool keeping $i$ missing
changes the surplus. By the
[row rule](Empty-Rows.md#the-row-rule),
every such replacement then gives mark $h$.

If there is an active departure, start
a path by such a replacement and finish
by inserting $i$, moving each point only
once and staying in the lower rank. We
can take $r$ exchanges within each pool,
since each has at least $r$ chosen and
$r$ unchosen points. Choose the first
arrival different from $i$ and, in the
pool of $i$, reserve $i$ for the last
arrival. From the first step on, the
current mark must be a departed point,
since each new mark is a departure and
no departed point is ever inserted again.
Thus the two ends have each other's marks
present, at distance $2r$, impossible.

With no active departure anywhere, each
mark is unchanged throughout the connected
subgraph missing that point. Two such
subgraphs for different points intersect.
A single point cannot mark all choices,
since some choices contain it. This rules
out the all-mobile case and proves that
there is exactly one mark $i$. The surplus
itself is constant on the half missing
$i$ by the step bound.

## The two halves of the band

Let $y$ be any choice containing $i$ with
a moving surplus at an empty reading or
leaf, marked at $j$. Take a lower choice
$x$ missing $i$, containing $j$, and at
distance greater than $r$ from $y$. Here
is an explicit construction. In $J$ select
$r$ points outside $y$, including $j$ if
it belongs to $J$. In $I$ omit $r$ points
of $y$, including $i$ if it belongs to
$I$. The required inclusions and exclusions
are automatic in the other cases and the
distance is $r+|y\cap J|\ge2r$.
This contradicts the distance tests.

A clean empty cannot occur on the half
containing $i$. An exchange keeping $i$
would require a moving surplus at its
neighbor. A static empty there persists
on every exchange within that half, since
correcting it would require just such a
surplus by the row rule. This is impossible
since the half is connected and the lower
rank has no static empties.

Now from a clean or static empty missing
$i$ insert $i$ within its own pool. This
again requires an empty or a leaf containing
$i$, impossible. Likewise from a mobile
empty marked elsewhere insert $i$ in its
own pool. The retained absence of the
mark forces a mobile empty or leaf at
the target. So every empty is mobile and
marks $i$.

For any $y$ missing $i$ compare it with
a lower $x$ missing $i$. Choose $x$ agreeing
also at the possible error point of $y$
if different from $i$. The distance is
strictly less than $q$ since both omit
$i$. At $y$ a triple or larger reading
would give excess at least four even
without an error, since the outer surplus
is off the moving lists. The only possible
error at $i$ itself is a surplus, and
the erroneous triples have omissions.
The same comparison excludes any error
at $PQ$ except possibly a surplus on
$i$ itself. In that last case $y$ has
offset two, so any exchange avoiding $i$
needs an omission on the arrival by gain
capacity. We have just excluded all
omissions on the half missing $i$. This
proves the state assertion there.

Finally suppose a leaf is marked at
$j\ne i$ and insert $i$. The surplus
is off this step and must be corrected.
The only target is the clean singleton
of the leaf. Indeed any further error
would have to save a moving change and
allow at most one reading difference.
The half containing $i$ allows no
erroneous state this close to the leaf's
singleton. Thus the losses are the
entire departing list and the original
surplus, exhausting capacity and excluding
loss of the reading name throughout this
departure row.
