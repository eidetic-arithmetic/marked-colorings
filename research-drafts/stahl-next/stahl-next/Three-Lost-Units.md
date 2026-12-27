# Moving two error owners and locating the first five units

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Distant copies of a deficit](Four-Unit-Copies.md#comparing-to-a-distant-copy-after-forgetting-one-error) ·
[Projected growth](Projected-Deficits.md#a-general-density-principle) ·
[Uniform point errors](Uniform-Point-Errors.md#the-stability-theorem)

## Result

Suppose a coloring of $KG(2n,n-1)$ with $W+3$ names meets
demands $1+e(S)$, with nonnegative integral point weights
of sum $W$. Take any monotone complementary extension
to the middle layer. Equalize by stars to weights $s$,
and write $E(X,Y)$ for palette distance minus $2s$ times
Johnson distance. Let $t$ be the first distance at which
$E\ge5$. This exists by the
[two-unit deficit](Two-Unit-Deficit.md#the-theorem).

Take a uniform ordered pair $X,Y$ at any prescribed distance
$d$, $1\le d\le n$. If $\Pr(E(X,Y)\le-4)=\alpha>0$ then
$$
             \boxed{t\ll\sqrt{n\log(2n/\alpha)}.}          \tag{1}
$$
The constant is absolute. No bound on the weights or
minimization of the extension is assumed. There are also
conclusions for deficits of **two and three**.

Use the [point assignment](#the-error-sets) below, with
one owner per retained name. An error shared by $X,Y$ is
stationary if its owner lies outside $X\triangle Y$.
Equation (1) also holds if $\alpha$ is the probability of
either of the following events.

* $E(X,Y)\le-2$ and there is **no** shared stationary error.
* $E(X,Y)=-3$ and there are no two shared stationary errors
  with **distinct owners on the same side**, meaning both
  in $X\cap Y$ or both outside $X\cup Y$.

Moreover for deficit three with $d\le n-4$ one can demand
[saturation on prescribed spare points](#the-saturated-rectangle)
as well. For example, if $t/\sqrt{n\log(2n)}\to\infty$,
then uniformly over distances the events bounded above
are rarer than every inverse polynomial. Thus among the
[local witnesses](Four-Unit-Copies.md#many-witnesses-of-the-deficit)
almost all must have excess $-2$ with a shared stationary
error or $-3$ with two such owners. We do not show that
either case is impossible.

## A bounded description for diameter four and larger diameters

We record a general way to use
[projected growth](Projected-Deficits.md#a-general-density-principle).
For a nonempty family $F$ of binary words of diameter at
most $D$ put
$$
                    N(F)=\bigcap_{w\in F} B_D(w),
$$
where $B_D$ is the closed Hamming ball. Use $N(F)$ as
the identifier of $F$. Any two families with the same
identifier have all cross distances at most $D$, since
$F\subseteq N(F)$. There is a positive integer rank
bounded in terms of $D$ alone and a bounded number of
witness words from $F$ such that any family of diameter
at most $D$ containing the witnesses has at least this
rank, and equality preserves the identifier.

Indeed any chain of such identifiers strictly decreasing
under inclusion has bounded length. At the first position
choose an arbitrary word $w_1$ from the defining family.
At each later position $j$ take a word $v_j$ in the
previous identifier and outside the current one, and
a defining word $w_j$ with $d_H(w_j,v_j)>D$.
For $i<j$ we have $d_H(w_i,v_j)\le D$, and $w_j$
itself belongs to the current identifier, hence to
all earlier ones. Translate $w_1$ to zero. All $w_j$
and $v_j$ now have support size at most $D$ and the
$w_j$ are distinct.

The supports of the $w_j$ of any one size cannot have
a sunflower of $D+2$ members (pairwise intersections
equal to a common core). For the last member at position
$j$, the set supporting $v_j$ misses some earlier petal.
It therefore has distance from that earlier member at
least its distance from $w_j$, impossible. This bounds
the length by the sunflower lemma. Explicitly a family
of $k$-sets without $a$ sunflower members has size at
most $k!(a-1)^k$. For $k>0$ a maximal disjoint family
has at most $a-1$ members, and their union meets all
sets. Some point belongs to at least the fraction
$1/(k(a-1))$, giving induction after its removal.
At $k=0$ there is at most one set.

Use as rank the greatest chain length ending at $N(F)$.
To select witnesses start with one word and keep adding
a word strictly shrinking the current intersection until
it is $N(F)$. Each step is a strict chain step, so the
count is bounded. Retaining these witnesses gives the
required property. This description allows arbitrarily
long connected paths of words at diameter four.

## The error sets

Only $t\ge 20$ needs proof. By splitting shortest
paths into lengths below $t$ and using complementation
we have
$$
          |E|=O(n/t)\quad\text{everywhere},\qquad
          E\ge-1\quad\text{above distance }n-t.                \tag{2}
$$
Use the [uniform point assignment](Uniform-Point-Errors.md#the-stability-theorem)
with weights $s$, with positive orientations as in its
[site consequence](Uniform-Point-Errors.md#the-stars-have-the-positive-orientation-at-the-sites).
Retain at most $s$ names per point and record the
remaining readings in $H$. Let $T(Y)$ be the retained
names wrong at $Y$, predicted by membership of their
owners. We have an integer $K\ll n/t$, $K\ge n/t$,
bounding the length of $H$, each $|T(Y)|$, and the sum
of shortages $\sigma_i$ below $s$. Writing $i(a)$ for
the owner of name $a$, we have
$$
 E(U,V)=d_H(H(U),H(V))-\sum_{i\in U\triangle V}\sigma_i+
        \sum_{a\in T(U)\triangle T(V)}(1-2[i(a)\in U\triangle V]).
                                                               \tag{3}
$$

## The saturated rectangle

Fix four points in $X\cap Y$ and four outside $X\cup Y$,
called spares. For the probability calculation choose
them uniformly on their respective sides, independently
given the pair. To strengthen the second event in the
result, take instead $E(X,Y)=-3$ with the following
rectangle **absent**.

There must be two shared stationary errors $a,b$ with
distinct owners on the same side as in the result.
Complement both sets if needed so that these owners
$i,k$ are in $X\cap Y$. For **every** two distinct
spares $j,l$ outside $X\cup Y$, set $Z=X-i-k+j+l$.
Then
$$
       E(X,Z)=2,\qquad E(Z,Y)=-1,\qquad
                   a,b\notin T(Z).                             \tag{4}
$$
In particular every first exchange in this rectangle
is full, all its changes avoid $P(X)\triangle P(Y)$,
and the two omitted names $a,b$ stay absent. Indeed
by (4) neither name is present at $X$ or $Z$ and
no shortest two-step route can undo a change. Since
a full step adding $j$ uses its entire
[gain list](Signed-Intervals.md#separation-by-the-departing-and-arriving-points),
both omissions persist on **all** exchanges at $X$
adding that spare and removing a point outside $\{i,k\}$.

## A polynomial coloring of the witnesses

Take the union of the event $E\le-4$, the event of
deficit at least two with no shared stationary error
and the strengthened event of deficit three with no
rectangle. Let $\alpha>0$ be its probability. Then
$d\le n-t$ by (2). Restrict
to a matching cube where, with the first $d$ axes
flipped from $Y$ to $X$, the event holds at a fraction
at least $\alpha$ of the vertices $Y$. Use the next
four axes to supply the spares, taking both points in
each axis, one on each side. Such a cube exists since
a random ordered matching and uniform transversal
realize the specified distribution by symmetry.

Fix the first $d+4$ bits of $Y$ so the conditional
event still has measure at least $\alpha$. In the remaining
cube of dimension $m=n-d-4$ we keep a part $B$ of
measure $\beta\ge\alpha n^{-O(1)}$ as follows.

1. Record $|T(Y)|$.
   Record the weight of $H(Y)$ and the sums of the
   indices of its ones and their squares. Thus two such
   words at distance at most four with the same data
   are identical. Indeed at most two indices are traded
   and their sum and sum of squares determine the multiset.
2. Give each retained name $a$ an independent uniform
   integer in $\{1,\ldots,M\}$, with
   $M=4K^2(2n)^4$. Encode the owner and this
   integer together as a single integer $h(a)$ in
   $\{1,\ldots,2nM\}$. Keep a vertex $Y$ when every
   $a\in T(Y)$ has code different from all other names
   occurring in $T(Z)$ for any $d(X,Z)\le2$,
   where the distance denotes Johnson distance on the
   entire middle layer. Some choice keeps at least half
   the event, by the union bound over at most
   $K^2(1+n^2+\binom n2^2)$ comparisons at each $Y$.
   Record the sums of $h(a)$ and $h(a)^2$ over $T(Y)$.

Use a largest common part of these data. We claim that
for $Y,Y'\in B$,
$$
   H(Y)=H(Y'),\quad |T(Y)\triangle T(Y')|\le4
             \quad\Longrightarrow\quad d(Y,Y')\le n-t-d .    \tag{5}
$$

## A comparison using just the shared errors

Assume the two premises of (5) at larger distance.
Use $X$ paired with $Y$. Write
$$
       U=T(Y)-T(Y'),\qquad V=T(Y')-T(Y).
$$
These sets have the same size, at most two, and can
be paired with equal codes, hence equal owners.
In particular $V\cap T(Z)=\varnothing$ at every
$Z$ within distance two of $X$, by the color test
at $Y$.

Take the owners of those members of $U\cap T(X)$
which are stationary and have the same membership
at $Y'$ as at $Y$. Denote this set of owners by $J$.
Choose $Z$ moving all points of $J$ from $X$, using
only spares besides, with the fewest possible exchanges.
Thus $Z=X$ if $J$ is empty. At most one exchange
suffices except for two distinct owners on the same
side, in which case take two spares on the opposite
side and use two exchanges. Write $h=d(X,Z)$.
All moved points have the same membership in $X,Y,Y'$
before the change. Hence
$$
   d(Z,Y)=d+h,\qquad Z\triangle Y\subseteq Z\triangle Y',
                \qquad d(Z,Y')=d+h+d(Y,Y')>n-t .
$$
For the containment and distance identity use also the
agreement of $Y,Y'$ on the first $d$ axes. In particular
$Z\triangle Y$ is disjoint from $Y\triangle Y'$.

Let $R$ count the names in $U\cap T(Z)$ whose owners
are stationary between $Z$ and $Y'$, and $S$ count
those whose owners move between them. We have
$$
                   E(Z,Y')\le E(Z,Y)+2R-2S .                   \tag{6}
$$
Indeed in (3) first enlarge the moving set, which
can only decrease the expression. Then replace each
member of $U$ by its mate in $V$. If the old name is
correct at $Z$ this has no effect since its mate is
also correct. Otherwise it contributes two with
the sign of the common owner.

Each of the $R$ names was **correct** at $X$, by
the definition of $J$. Its owner did not move from
$X$ to $Z$ or from $X$ to $Y$. Thus it changed both
from $X$ to $Z$ and from $X$ to $Y$. Subtracting such
overlaps in the triangle estimate gives
$$
          E(Z,Y)\le E(X,Y)+E(X,Z)-2R .
$$
Combining with (2) and (6),
$$
         -1\le E(Z,Y')\le E(X,Y)+E(X,Z)-2S
                            \le E(X,Y)+h-2S .                  \tag{7}
$$

For deficit at least four this is impossible. For
deficit at least two with no shared stationary errors
we have $h=0$, also impossible. At deficit three we
must have $h=2$ with equality throughout. Thus both
members of $U$ are shared errors with distinct owners
on the same side. We have $R=0$ and by equality also
$S=0$. Every choice of the two spares on the opposite
side works in the same comparison, giving precisely
(4). This contradicts absence of the rectangle and
proves (5).

## Growth on the matching cube

At $Y\in B$ mark the axes containing any short point
or owner of an error of $T(Y)$, at most $2K$ axes.
Set $a=t-4$. On deleting at most $a/4$ axes,
project just the vertices with no marks in the
deleted axes. At a point of the projection take
the family $F$ of words $(T(Y),H(Y))$ over its
surviving preimages. These words have diameter at most
four by (3), since their varying axes are unmarked
at both ends and their distances are below $t$.

Use the [bounded description](#a-bounded-description-for-diameter-four-and-larger-diameters)
at $D=4$. Two points making the same choice have
witnesses at word distance at most four. Hence the
$H$ readings agree by the coloring, and (5) bounds
the distance also after projection by $m-a$.
The boundedly many witness words survive on deletion
of any axis not marked by the chosen preimages.
The [density principle](Projected-Deficits.md#a-general-density-principle)
gives
$$
                    a\ll K+\sqrt{n\log(2/\beta)} .
$$
We conclude
$$
            t\ll K+\sqrt{n\log(2n/\alpha)} .
$$
Since $K\ll n/t$, this proves (1).
