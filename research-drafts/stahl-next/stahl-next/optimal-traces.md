# Pooling outside points in a Kneser coloring

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge2$, $|D|=d\ge 2k-2$, and prescribe any linear forest on
$D$. Call a set admissible if it contains none of its edges. Let
$H$ be a nonempty finite set of outside points. Color the admissible
$k$-sets of $D\cup H$ using at most one outside point per set,
giving disjoint sets different names. Use a palette $C$ of size
$$
                        d-2k+2+|H|.
$$
Suppose each $h\in H$ has a list $R_h$ of at least $|H|-1$ names
from $C$ absent on the admissible $k$-sets of $D+h$.

Then **no further point $x$ can be added with the same palette**
even if we only color the admissible sets with at most one outside
point. In particular this applies to a further point whose palettes
are only required to meet $C$ on these sets.

## Proof

For nonempty $J\subseteq H$ we have
$$
                  \left|\bigcap_{h\in J}R_h\right|\le |H|-|J|
                     \qquad (|J|\le2).
$$
Indeed for a pair prescribe their edge, and in either case extend
the prescriptions to a cyclic order of $D\cup J$. Every stable
set uses at most one outside point, so Schrijver gives the bound.
Whenever a count here or below is on $2k-1$ points, use the
existence of one admissible $k$-set, by taking alternate points
of a linear order extending the paths. No cycle bound at that order
is needed.

Let $R$ be the union of all the $R_h$. On $D$ all these names
are absent from admissible sets, so $|R|\le |H|$ by the same
argument, with the count trivial when $d=2k-2$. If $|H|\ge2$,
it follows that $|R|=|H|$ and the sets $R\setminus R_h$ are
distinct singletons. For $|H|=1$ the conclusion of the theorem
follows by prescribing the edge joining the two outside points.
Henceforth take $|H|\ge2$ and put $L=C\setminus R$.

Suppose the further point $x$ exists. Replace all the points of
$H$ by a single new point $s$. Use the palette $L$ and one extra
name, on $D\cup\{x,s\}$ with the same forest. Keep the original
colors on admissible sets in $D$. At $T+x$ use a name in $L$
from that site whenever possible. At $T+s$ take any name in $L$
used at one of the sites $T+h$. Use the extra name when these
choices fail and on every site containing both $x,s$.

No two disjoint sets have the same name in $L$, since these
choices come from disjoint original sites whenever the new sets
are disjoint. If $T+s$ uses the extra name, the original
$T+h$ use **all** of $R$ as $h$ varies. Hence for any $T'$
disjoint from $T$, the set $T'+x$ must have a name of $L$.
Thus the extra name is also valid. Completing the forest to a
cycle gives $d-2k+3$ names where Schrijver requires $d-2k+4$,
a contradiction.

## A version with two groups

The last argument only needs two disjoint groups of outside points,
and a palette of $d-2k+2$ names on the inside. For each group
call an admissible $(k-1)$-set deficient if **none** of its
extensions by one point of the group has a name in that palette.
There must be disjoint deficient traces, one for each group.
Otherwise pool each group to its own point, and color both kinds
of deficient extensions and sets containing both new points with
the one extra name. This version allows any number of original
names outside the inside palette.
