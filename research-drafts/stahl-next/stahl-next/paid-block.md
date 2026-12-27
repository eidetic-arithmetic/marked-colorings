# Paying a whole marked center in a six-point block

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass saving on five-sets at $n\ge14$ with six
positive weights, **at most one marked point can pay its
entire weight in Hilton–Milner classes centered there**. This
holds for arbitrary positive integer weights. Thus with six
doubles at most seven weight units in total can pay for these
classes, counting only up to two at each point.

The [unit case](two-hm.md#theorem) will be the last step of
an induction. The new point is to use Hall's theorem to make
the repeated blocks small.

## Dropping several names

On $N\ge8$ points $V$ give each five-set at least one name.
With two additional points $a,b$ give each $X+a,X+b$ on an
ordinary four-set $X$ at least $t+1$ names, where $t\ge1$.
Use a common palette of $N-4+t$ names and require disjoint
palettes at disjoint sites. Suppose deleting any $v\in V$
leaves at most $N-4$ names on this system.

Then at least $t$ names are absent from the five-sets of $V$.
For $t=1$ use the [two-column lemma](two-hm.md#two-columns-with-a-name-lost-at-each-point).
To induct it suffices to find a single such name, since removing
it everywhere loses at most one choice per column and preserves
the deletion bounds.

Suppose $t\ge2$ and every name occurs on the five-sets of $V$.
Join each point to every name lost by deleting it. Point degrees
are at least $t$, and name degrees at most five. Thus we can
assign each point an adjacent name, with at most $\lceil5/t\rceil$
points per name. Indeed any $l$ points together have at least
$lt/5$ neighbors, so use Hall with $\lceil5/t\rceil$ copies
per name. Every site using a
name must contain its entire block of assigned points.

Write $r$ for the number of blocks of size at least two,
$s$ for their total size and $h=s-4+t-r$ for the number of
unassigned names. If $r=0$, a column over any four-set has
only $4+h=t$ choices. If $r=1$, use a four-set with all but
one of the block points, giving at most $5-s+h=t$ choices.
So $r\ge2$.

On the $s$ points use only sites containing no whole block.
These can use just the $h$ unassigned names. Prescribe an edge
in each block and the edge $ab$, and extend them to a cycle on
the $s+2$ points. For $s\ge8$ Schrijver gives $h\ge s-6$, so
$r\le t+2$. For $s<8$ the same bound follows from $2r\le s$.

Take eight points including as many of the $s$ as possible,
split into two four-sets neither containing a whole block.
For $s\le8$ put one point of each block on each side and
complete arbitrarily. For $s>8$ use four blocks if possible,
one point from each on each side. Otherwise $s=9$ with three
triples, so use one from each on each side and complete in
two different triples. The two disjoint column sites need
$$
                         h+\max(0,8-s)\ge2t+2.
$$
Thus $s>8$ and $s\ge t+6+r$. For $t\ge3$ this contradicts
$s\le2r$ and $r\le t+2$. For $t=2$, $s\le3r$ leaves just
$r=4,s=12,h=6$.

Take nine points from three of the four triples, ordered
cyclically by repeating the three block labels three times.
Every four- or five-point window avoids whole blocks. Moving
a four-point window forward four places exchanges the two
column lists and complements both within the six names, by
disjointness and their sizes. After nine steps we return
to the same window, so the two lists there are complementary.
The opposite five-point window needs a name outside both.
This proves the induction.

## Returning to four marks

Suppose $a,b$ can both pay their entire weight this way.
Their weights equal the minimum weight $t$, by
[one-exception repair](repair.md#one-exception). Write
$T$ for the four other marks of total weight $w$. Every
exception at $a$ is $T+b$, and vice versa. The palettes
at the two sites are identical and tight of size $1+w+t$.
Erase the $2t$ classes and the weights at $a,b$. There
remain $n-9+w$ names and only the two top sites can be short.

Take $V$ the $N=n-6$ originally ordinary points. The
five-sets of $V$ and the two columns on $V$ as above originally
avoided the entire common palette, by disjointness. They thus
use at most $N-4+t$ names and have the required numbers of
choices even after the erasures. After deleting $v\in V$
they avoid all $1+w$ names at $T+v$, none of them erased,
so they use at most $N-4$ names together.

Choose ordinary names avoiding the $t$ obtained above, using
the extra column choices. On sites containing both $a,b$
choose freely. Deleting any one point of $V+a+b$ leaves at
most $N-4$ ordinary choices by construction at $a,b$ and by
$T+v$ elsewhere. This is exactly the
[return to four marks](two-hm.md#returning-to-four-marks).
The size of the two top losses is immaterial once all the
singleton deletion bounds have been recovered.
