# An adjacent ordinary match at the three-exchange boundary

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Adjacent ordinary readings](Adjacent-Ordinary.md) ·
[Nonincident readings](One-Step-Faces.md#the-three-exchange-boundary)

## Result

The [adjacent-match theorem](Adjacent-Ordinary.md#result)
holds also for $r=3$. Thus at the remaining gap
$q+r=n+1$ with $q\ge2r+1$ it holds without further
restriction on the thresholds.

Assume $r=3$ and use the hypothesis of no adjacent
ordinary match. The diameter-two arguments remain
valid. On faces of diameter three a singleton $a$
and a nonincident pair $B$ may have distance three.
We show that this cannot happen on a paired face,
and also exclude the two opposite nonincidences
needed for the signed ordinary vectors.

## A complete grid

Take $a,B$ on one side at positions $x,y$. Use the
[three-by-three grid](One-Step-Faces.md#a-grid-between-nonincident-readings)
between them, again with full common lists since
$n-r<q$. Let $i$ be a departure and $j$ an arrival
from $x$ towards $y$. The two sets of natural lists
are $A_i,B_j$. From the singleton the losses and
gains are $C_i,D_j+\lambda$ and from the pair the
reverse gains and losses are $C_i,D_j+\mu$.

In fact **every** $C_i=A_i$. Recall that an exceptional
row would replace one natural name by $a$, and there
is at most one such row. The cited calculation on
the correct rows excludes two list extras. If just
one extra is a list name, that extra off its column
already costs an error, leaving no room for an
exceptional row. If both extras are residual, $D_j=B_j$.
On an exceptional row the first neighbors from the
singleton would have a surplus at reading $\lambda$,
forcing $\lambda$ to be $L$ or $R$. The reverse neighbors
would have an omission at the pair $a\lambda$, forcing
that pair to be $PQ$, a contradiction.

Write $B=bc$, with $b$ the residual extra $\lambda$
if $\lambda$ is residual, or the member of $B$ other
than $\mu$ if $\lambda$ is a list name. The complete
grid takes the following forms. A sign on a point
denotes a surplus or omission on that list. The two
columns concern the neighbors obtained by exchanging
$i,j$ from the respective ends.

| Mode and condition | From $a$ | From $bc$ |
|---|---|---|
| 0, both extras residual | $ab$ | $b$ |
| 1, $\lambda$ on list $e$, $j\ne e$ | $a$ with $+e$ | $b$ |
| 1, $j=e$ | $ab$ | $\varnothing$ with $+e$ |
| 2, $\mu$ on list $e$, $j\ne e$ | $ab$ | $bc$ with $-e$ |
| 2, $j=e$ | $abc$ with $-e$ | $b$ |

Indeed off an exceptional column $D_j=B_j$, and in
that column $D_e$ replaces the list extra with the
residual name from $B$ unused by the two extras. This
follows from disjointness and the size $s$ of each
common list. In particular $ab$ is an ordinary pair,
so $a,b,c$ are consecutive in this order along the
four-cycle of ordinary pairs.

## Two simultaneous grids

The following two combinations are impossible:

* grids with the same path $a,b,c$ on both sides,
* a grid with path $a,b,c$ on one side and $c,b,a$
  on the other.

Here is the [full finite check](nonincident_grids.py).
There are six or seven free points. Use the side with
free rank three first. By permutation put its two
end triples at masks $7,56$, and use bit $8$ if a
column is exceptional. On the other side take any
ordered disjoint triples for its two sets of exchanged
points and include every remaining free point at both
ends. Use all three modes there and all choices of
an exceptional column. Reindex the second side by the
internal antipode, so exact pairs have equal positions.

1. Exclude equal ordinary readings at positions of
   distance zero or one.
2. For any two opposite entries with errors on distinct
   points, or at most one error, compute the excess as
   reading distance plus one for every mark with equal
   actual point memberships and minus one at every
   other mark. Actual memberships agree precisely on
   the symmetric difference of the reindexed positions.
   Require nonnegative excess, strict on exact pairs.
3. At positions a step apart with known zero excess,
   compare the two first steps if both targets are
   recorded. These are the steps in
   [the exchange test](Nearest-Ordinary.md#the-exchange-test-at-the-last-gap).
   Their starting offsets agree and belong to
   $\{0,1\}$, and their common lists are full. Thus
   at offset zero their losses among the residual names
   agree, and at offset one their residual gains agree.

The numbers of cases after successive tests are as follows.

| Free points | Orientation | Initial | After 1 | After 2 | After 3 |
|---:|---|---:|---:|---:|---:|
| 6 | Same | 420 | 0 | 0 | 0 |
| 6 | Reversed | 420 | 0 | 0 | 0 |
| 7 | Same | 2940 | 3 | 2 | 0 |
| 7 | Reversed | 2940 | 6 | 0 | 0 |

Replay with

~~~sh
python3 -B nonincident_grids.py
~~~

## The sphere argument

The same-path exclusion applies on paired faces,
because a shared singleton and nonincident pair
determine the middle name $b$ uniquely. Thus ordinary
readings on paired faces still have diameter at most
two. The reversed-path exclusion is precisely the
[two opposite nonincidences](One-Step-Faces.md#two-opposite-nonincidences).
Consequently [the unpaired vector argument](One-Step-Faces.md#the-unpaired-vectors-at-the-boundary)
applies too. Use its small perturbation of $u$, fixing
the new generic vector in
[the six coordinates](Adjacent-Ordinary.md#the-six-coordinates)
after that choice. When a five-dimensional paired
face with three readings lies below an unpaired top
face, the perturbation forces all three lower readings
with the one prescribed sign, again on the side ruled
out by [the two grids](Adjacent-Ordinary.md#three-readings-on-six-free-points).
All other cases apply unchanged, proving the result.
