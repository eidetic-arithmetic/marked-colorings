# At equality the four-unit distance exceeds twice the three-unit distance

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Odd boundary](Odd-Central-Ranks.md) ·
[Single deletions](Central-Deletions.md) ·
[Orienting deletions](Central-Orientation.md)

## Result

Take a minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances).
Then
$$
                  q+r=n\quad\Longrightarrow\quad q\ge2r+1 .
$$
In particular $n\ge3r+1$ in this case.

By the [odd boundary](Odd-Central-Ranks.md#result)
it suffices to exclude $q=2r$. Use a
[full shortest four-unit interval](Full-Four-Interval.md#result)
oriented with offsets one and the notation of
[central orientation](Central-Orientation.md#result).
Thus on the middle product
$$
                       J(2r,r)\ \square\ J(2r,r)
$$
we have the high reference state, a stable
deletion outside $U$, or a moving deletion
on an internal list. Two distinct stable
deletions cannot be adjacent, as the step
would need $2s+2$ changes. Every pair of
opposites has a stable deletion on at least
one side.

## A square with alternating deletions

Suppose a square has two distinct stable
deletions $c,d$ at opposite corners $x,y$.
Then $d(x,y)=2$ and $E(xK,yK)=2$, by the
four natural moving lists and the two
distinct deletions. Thus **both other vertices
are high**. Indeed every path of length two
between the corners has two full steps, so
the offset goes from zero to one and back.

We claim that the antipodal square cannot
also have two distinct stable deletions.
If it did, these would occur at the opposites
of the other two vertices $a,b$, since a
high choice cannot be opposite a high choice.
So $a,b$ also have distance two.

There is a further internal choice $z$ adjacent
to all four $x,y,a,b$, allowing it to leave the
middle product. Indeed there are four ways to
make the first exchange from $x$ toward $y$,
by crossing the two departures with the two
arrivals. The intermediates $a,b$ use different
departures and different arrivals. Either unused
cell gives such a $z$.

At $zK$ the palette is exactly the high
reference with the natural lists for $z$.
In fact both known steps from $xK$ toward
$yK$ lose the departing list and gain the
arriving list plus $c$. All four steps are
full, so losses depend only on the departing
point and gains only on the arriving point by
[separation](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
This gives the assertion for the unused cell.
The same argument from $-aK$ toward $-bK$
shows that $-zK$ also has the high reference
reading, since $-x,-y$ are the two known high
intermediates.

It follows that $E(zK,-zK)=0$. Hence the
exterior interval $zK,zV$ has excess three
at length $r$, with [full lists](No-Short-Columns.md#result).
On every step $K\to T=K-u+v$ at $zK$ the
natural lists are unchanged, the new offset
is zero, and the losses are
$$
                            D_u+\alpha
$$
with $D_u$ disjoint over rows, by
[rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates).
In particular at most one name is lost in
every cell.

But $E(xK,-xK)=1$ since $-x$ is high. Therefore
each exterior step at $xK$ avoids $U$ and $c$ by
[the remaining-distance comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
Thus $xT$ has the natural lists and still lacks
$c$. On the step $zT\to xT$ the departing list
already uses the [entire loss capacity](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
$s$. So $zT$ must lack $c$ too. The same
argument with $y$ requires $zT$ to lack $d$.
Both were present at $zK$, forcing two losses
in every cell, a contradiction.

## Winding on the middle product

Choose nonzero vectors $v_c$ in the plane for
the stable deletions, any two linearly independent.
Put $v(x)=v_c$ for a stable deletion $c$ and
zero otherwise. Use the odd map
$$
                            F(x)=v(x)-v(-x)
$$
except at two copies of the same stable
deletion $c$. There put $F(x)=v_c$ if the
first side is marked and $-v_c$ if the second
side is marked, using
[the orientation rule](Central-Orientation.md#result).
The map is nonzero and odd at every vertex.

On any edge or triangle there is at most one
distinct stable deletion on the first side, and
likewise on the opposite side. Whenever this
holds on a connected subgraph, its vectors
lie in a common open half-plane through the
origin. Indeed different names $c,d$ on the
two sides give nonzero nonnegative combinations
of $v_c,-v_d$. With only one name in total
the orientation rule gives a constant vector.
Hence linear interpolation along edges avoids
zero, and every triangle has winding zero.

The same holds on a square unless one side has
two distinct stable deletions. By the square
argument above the other side then has just one
distinct stable deletion, say $e$, which must
occur opposite both high choices. Taking the
side with two distinct deletions first, $F$
therefore takes the value $-v_e$ at both high
choices. The square retraces its segments and
again has winding zero.

All loops in the product have winding zero.
Indeed moves in different factors commute by
squares, reducing to loops in each Johnson graph.
Fix a base point and use distance from it. Any
edge within the outermost positive layer of
a loop has a common neighbor one layer lower,
giving a triangle move. For an exchange between
two points outside the base, replace the exchanged
point by a missing base point. For an exchange
between base points, include both by removing
a common point outside the base. After these
moves each outermost vertex lies between two
lower neighbors. They either coincide, are
adjacent, or arise by distinct departures and
distinct arrivals toward the base. In the last
case perform both exchanges for the fourth
corner of a square two layers lower. This
reduces the maximum distance by backtracks,
triangles and squares.

Finally take any path from $x$ to $-x$ and
follow it by its antipodal image. The argument
increments of $F$ repeat, and the first half
has total increment an odd multiple of $\pi$.
This loop has odd winding, a contradiction.
