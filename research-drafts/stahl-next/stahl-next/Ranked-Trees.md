# Alternating ranks around a tree path

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Signed tree weights](Tree-Path-Counts.md#the-signed-weight-of-a-tree) ·
[Uniform geodesic projection](Tree-Retractions.md#a-uniform-projection-to-geodesics)

## An order theorem

Put $n=2m\ge4$ and $l=n-1$. Order the complementary pairs of
$m$-sets arbitrarily. On each ordered tree path
$X_0,\ldots,X_l=\bar X_0$ read the ranks of the first $l$
vertices cyclically. These ranks are distinct by the
[subforest observation](Tree-Errors.md#the-law). Rotate to
start at the median rank.

**The signed probability that all subsequent ranks alternate
below and above the median, starting below, is**
$$
                         \binom{2m-2}{m-1}^{-1}.                   \tag{1}
$$
Here the signed measure is the [normalized tree measure](Tree-Retractions.md#a-uniform-projection-to-geodesics).
In particular such a path exists for every order. Its $m$
highest ranks are at the even sites after rotation, with the
least of those $m$ at site zero. The probability in (1)
agrees with that for a random ordering of the ranks.

The proof uses tensor powers with a cyclic shift twisted by
complement. A high tensor power allows us to distinguish sites
that stay occupied throughout a path from those visited only
during part of it.

## The tensor identity

Take $V,J,A$ from the [reflection calculation](Exchange-Forests.md#reflection-in-the-middle-exterior-power).
For an odd positive integer $b$ use $V^{\otimes b}$, and put
$$
       A_b=\sum_{i=1}^b A_i,\qquad
       S(v_1\otimes\cdots\otimes v_b)
            =v_2\otimes\cdots\otimes v_b\otimes Jv_1 ,
$$
where $A_i$ acts on factor $i$. We use $S^{-1}$ for the closing
operator in the trace, so the required endpoint of a path on
tuples is the shift $S$ of its start, ignoring basis signs.
The form $A_b$ commutes with $S$ and is flat since forms on
distinct factors anticommute in degree one.

Write $W_b(U)=\int\operatorname{tr}(S^{-1} U^l)$ on the same
sphere. Then
$$
          W_b(A_b)=b^m W_1(A),\qquad
          W_b(B_b)=4^{1-m} W_b(A_b),                              \tag{2}
$$
where $B_b$ keeps just the entries changing an arbitrary binary
sign on tuples that reverses under $S$. For the first identity
expand $A_b(\sum_i A_i^2)^{m-1}$. Each of the $b^m$ terms
contributes the same trace, since closing the tensor factors
concatenates their products with $J^{-1}$ and at most one
factor has odd degree. For the second identity apply the
[winding argument](Exchange-Forests.md#a-winding-identity)
with $S^{-1}$ replacing $J$. It uses only flatness, commutation
and reversal by conjugating with the diagonal signing. Replacing
$J$ by $J^{-1}$ in the original trace changes at most a common
sign.

An individual term has $l$ exchanges, each in one factor.
Concatenating the walks in factor order gives a Johnson walk
to a complement. The same edge forms as in the original trace
force a spanning tree. The contribution has the weight of
that tree path multiplied by the sign of the permutation taking
the concatenated edge order to the chronological order of moves
in the tensor product. Indeed the matrix coefficients concatenate
without a sign change and only the order of the one-forms changes.

## The signing on tuples

A tuple on such a walk can be read as $b$ tokens on the cyclic
list of $l$ sites of the concatenated path. Read them in order,
complementing the labels on crossing the end of the list.
During the walk each token moves forward from its initial
position to the next token's initial position. Each of the
$l$ directed edges is traversed exactly once in total. Tokens
never pass each other. Conversely these rules recover the walk
from the initial tokens and their schedule of edge traversals.
When several tokens coincide, the last in their cyclic order
is the one to move forward. In the case of tokens at only one
site we allow all choices consistent with the tuple endpoint.

When at least two sites are occupied, select the occupied site
of lowest rank. Use the first token of its block in the twisted
cyclic order, where the predecessor of the first tensor factor
is the complemented last factor. With positions numbered from
zero, if the selected token is at position $j$ and carries set
$X$, give the tuple sign
$$
                         (-1)^j h(X)
$$
for any fixed antipodal signing $h$. This reverses under $S$
since $b$ is odd. The rule is well-defined whenever the occupied
complementary pairs occur in single cyclic blocks, as they do
on our walks. On the remaining shift orbits extend the signing
arbitrarily subject to reversal. This is possible since
$S^b$ complements every factor and $S^{2b}$ acts trivially
on the labels, so each orbit has even length.

## Counting persistent sites

Call a site persistent if occupied throughout the walk. We can
repeat a schedule by shifting the tuple by $S$, so this
notion does not depend on the chosen initial time. Each site
has one arrival and one departure per period. A site that is
not persistent has at most one token at any time.

For a fixed underlying tree path and a fixed chronological
permutation, the number of walks with $s\ge1$ persistent sites
is $O(b^s)$ as $b$ tends to infinity. Indeed the initial counts
at the persistent sites give $O(b^{s-1})$ choices since their
sum is fixed once the other counts are known. There are at
most $2b$ ways to offset the token order and choose the initial
orientation. These data determine the tuple schedule, including
any split of a block at the cut between first and last factors
by keeping the ordered tokens on the doubled path. Equivalently
the index of the token crossing one fixed edge determines the
indices crossing all other edges from the initial counts.
There are at most $l$ nonpersistent tokens, so for $b>l$
some site is persistent.

Suppose every move changes the tuple sign. If at least two
sites are persistent, a move between two persistent sites
leaves the occupied support unchanged. To reverse the sign
it must arrive at the selected site, since this is the only
block whose first token matters. Hence at most one edge between
persistent sites is possible, entering the least of them.
A cyclic list with $s$ persistent sites has at least $2s-l$
such edges. Thus $s\le m$, and only $s=m$ can contribute
at order $b^m$ in (2).

When $s=m$, rotate the sites to put the unique edge between
persistent sites last in the spatial order. The persistent
sites are $0,2,\ldots,2m-2$, and site zero has least rank
among them. Arrival at each transient odd site must make
that site the selected one. Otherwise the selected first
token is unchanged. Thus every odd site has lower rank than
site zero. This is exactly the event of (1).

## The leading coefficient

Fix a cyclic tree path satisfying the event, identifying
rotations that complement the sites passed over. It represents
$2l$ original paths, with identical signed weights. Indeed
the exchanged pairs are distinct, and rotating an odd number
of steps cyclically preserves the exterior sign. The matrix
coefficients at the closure agree by commuting $J$ with the
exchange operators before taking the trace. Fix one orientation
starting at the median. Write $k=m-1$.

Start the chronological count just after the unique move
between persistent sites, from $2k$ to zero. No transient
site is then occupied since every such site has priority over
site zero. Count the schedules up to the next such move, which
we take last. Each transient site has an arrival and a departure.
An arrival must take priority and a departure must give it up.
Indeed a departure from a nonselected transient site could
only change the sign by arriving at the selected site, but its
destination is a persistent site other than zero. Hence the
intervals of occupation of the transient sites are disjoint
or nested, with a lower rank inside a higher one. Conversely
any such schedule changes the identity of the selected site
at each arrival and departure.

There are $(2k-1)!!$ schedules. Insert sites from highest to
lowest transient rank, putting the two consecutive events for
the new site into any gap of the current word, including its
ends. Deleting the lowest rank first reverses the construction.
All these schedules have even permutation sign relative to
the spatial order, since each insertion moves a pair as a
unit past individual events. The final move to zero is also
last in the spatial order.

Let $u_0,\ldots,u_k$ be the initial token counts at sites
$0,2,\ldots,2k$. Their sum is $b$. To keep the sites persistent
each count has lower bound one or two according to the schedule.
For a transient site $2i-1$, the position of its token upon
arrival is, modulo two,
$$
                 u_0+\cdots+u_{i-1}+\text{a fixed bit},
$$
where the bit depends only on the schedule. Use the tuple
starting with the first token at site zero so that none of the
first $2k$ moves crosses the end of the list. At arrival the
sign must be opposite to the previous sign. Since the initial
sign is fixed, these requirements prescribe each of the $k$
prefix parities uniquely. They suffice for the departures too.
Over a whole nested interval the previously selected first
token is unchanged, and the interval has an even number of
moves. This proves the departure condition starting with the
innermost intervals. The final move gives the opposite sign
by the shift rule.

Consequently the individual count parities are fixed by the
prefix parities and the odd total. The number of choices is
$$
               \frac{b^k}{2^k k!}+O(b^{k-1})
$$
by subtracting the prescribed minima of those parities and
counting weak compositions. Each choice gives $2b$ tuple
offsets by applying the twisted shift, all distinct since
there are multiple distinct blocks and shifting by $b$ takes
complements. There are also $l$ chronological origins, all
distinct by the edge labels. These choices count every walk
once since the median site and the unique persistent-to-persistent
move specify both cuts. Cyclic shifts of the time order and
the spatial order preserve the sign. For the time order,
commuting the closing shift through a move relabels its tensor
factor by that same shift, again preserving the trace.

Relative to the $2l$ original paths, the total multiplier for
this cyclic path at leading order is therefore
$$
               b^m\frac{(2k-1)!!}{2^k k!}
                     = b^m 4^{-k}\binom{2k}{k}.
$$
All other contributions are $O(b^{m-1})$ altogether since the
underlying paths and permutations are finite at fixed $m$.
Comparing with (2) and dividing by $W_1(A)\ne0$ proves (1).

A possible application to a signing uses the two tiers given
by multiplying the sign by a fixed point's membership sign.
The product is constant on complementary pairs. If the even
packet is a geodesic and lies in one tier then it gives a
one-change geodesic for the original signing. The order
theorem alone does not impose these two additional properties.
