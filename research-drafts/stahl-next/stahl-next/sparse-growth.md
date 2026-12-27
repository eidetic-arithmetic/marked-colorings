# Palette growth with a few larger deletion lists

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Choose a proper coloring of the five-sets of $N\ge16$ points
with $h\le4$ sites omitted. Write $P(v)$ for the colors used
off $v$ and put
$$
                     b=\sum_v (|P(v)|-(N-6))_+ .
$$
Suppose $b\le6$, with $b=0$ required if $h=4$. Then at most
**$N-4$ colors** occur. If $b\le4$, at most **$N-5$** occur.

As in [palette growth](palette-growth.md#common-points-of-a-color),
write $r=N-6+t$ for the number used and form each color's
core by intersecting all sites of that color. The sum of core
sizes is at least $tN-b$. If $H$ cores have size at least three,
$$
                3H\ge tN-b-2r=(t-2)N+12-2t-b.                \tag{1}
$$

### Losing colors on a cycle

A linear forest having an edge in each of $l$ specified cores
and each omitted site suppresses those $l$ colors on the
stable sites of a cyclic order extending it. Thus $l\le t+2$
by Schrijver. We use the [linear forest lemma](five.md#a-general-cycle-lemma).
At step $i$, starting from zero, an edge inside a set of size
$k$ can be prescribed when $i<2k-2$. If $i<2k-4$ one can
reserve this step to avoid crossing one later cut, so it does
not count against the later bound. Use the omitted five-sets
last.

If $H\ge t+4$ with $t\ge3$, delete a point losing $l\ge t$
colors, possible by the core sum. At least $t+4-l$ of these
cores remain if that number is positive. Suppress this many,
at most four, then prescribe edges in up to four omitted sites.
There are at most $r-t-4=N-10$ colors left on the stable sites
of $N-1$ points, a contradiction.

By (1) this excludes all $t\ge4$. At $t=3$ only $H=6$ remains,
since $3H\ge16$. At least five of these six cores have size
at least four, since their excess in size above two totals
at least sixteen. Also $h\le3$ since otherwise $b=0$ forces
$H\ge7$. Prescribe a triple and five four-sets in these cores,
reserving the triple for the last omitted site if there are
three. This suppresses six colors, impossible.

### Five cores at a time

Suppose $t=2$ and $b\le4$. Now $H\ge2$. We seek five cores
to suppress.

* With five triples take those, reserving the first step for
  the fifth and the second for the last omitted site if $h=4$.
* With exactly four cores of size at least three and a further
  pair, take the pair first and reserve the first triple for
  the fourth triple. If $h=4$, (1) with $b=0$ requires at
  least one of the four cores to have size at least four.
  Use a four-set last among them, freeing the reservation
  for the fourth omitted site.
* With four such cores but no further pair, the core sum gives
  $2N-4\le20+N-8$. This requires $N=16$ and every remaining
  core a singleton. On eight points avoiding the singletons,
  even four full families through triples have at most
  $4\binom52=40$ members, below $\binom85-4$.
* With three such cores, one has size at least four since the
  required total excess above two is at least four. There are
  two further pairs, since otherwise the core sum is at most
  $15+2+N-8<2N-4$. Use both pairs, two triples and a four-set.
  If $h=4$, the required excess is eight and all three large
  cores have size at least four. Use a four-set at step two,
  reserving it for the fourth omitted site.
* With just two such cores at least one has size at least four
  and $h\le3$. At most two other cores have size below two,
  since the two large cores contribute at most six excess
  units. There are at least eight pair cores. Take three forming
  a linear forest, allowing repeated edges. Then take a triple
  and a four-set as required. If no such three pairs exist,
  the edges must be distinct and pairwise intersecting, since
  two disjoint edges admit any third. They form a star. Deleting
  the center already loses at least eight colors, impossible
  by Schrijver on the remaining points after prescribing edges
  in the surviving omitted sites.

This proves the theorem.

## Two successive deletions

Take $m\ge17$ points with up to four ordinary five-sets
omitted. Write $p=m-8$ and $P(A)$ for the colors used off $A$.
Suppose for pairs $E$ we have
$$
 |P(E)|\le p+1+\lambda(E),\qquad
 0\le\lambda(E)\le2,\qquad
 \sum_E\lambda(E)\le7,\qquad \sum_{E\ni v}\lambda(E)\le6
$$
with integer allowances, all zero if four sites are omitted.
Then
$$
     |P(\varnothing)|\le p+3,\qquad |P(\{v\})|\le p+2
                       \quad\text{with at most one exception of }p+3.
$$
Indeed apply the theorem off each $v$. An exception needs
five units incident at $v$. Two exceptions would require at
least eight units since their shared pair costs at most two.
Apply the theorem on the whole ground with $b\le1$, still zero
if four sites are omitted. In particular **every set of size
at least two leaves at most $p+2$ names** by inclusion.

## Omitting everything inside six points

Keep the same definition of $b$. The following bounds also
work at smaller orders. In the first three rows we may omit
arbitrary five-sets **inside a fixed six-set**.

| Order | Excess $b$ at most | Total number of names at most |
|---|---:|---:|
| $N\ge12$ | 0 | $N-5$ |
| $N\ge12$ | 2 | $N-4$ |
| $N\ge13$ | 3 | $N-4$ |
| $N\ge13$ without omissions | 9 | $N-4$ |

After prescribing at most five edges in the cycle argument
we can prescribe **two disjoint edges** inside the six-set.
First take one, using an existing edge if available. Among
the four remaining points at most five edges cross the cut,
so we can take a second. These two edges suppress every
omission. After a deletion one can pad the block back to six
points, retaining all surviving omissions inside it.

Use (1) and the point deletion whenever $t\ge3$ and
$H\ge t+4$. In the first three rows this leaves only $t=3$,
$H=6$ with total excess over size two in the six cores at
least sixteen. At least five cores have size at least four
and at least four have size five. Prescribe a triple and
four four-sets, then suppress the omissions and finally the
last five-set, with at most seven preceding edges. This
suppresses six names, one too many.

At $t=2,b=0$ use the
[original proof](palette-growth.md#two-colors-lost-at-every-point).
Any five large cores, or four and a pair, still allow the
omissions to be suppressed afterward. Four large cores with
no further pair require $N=12$ and four names each used
on just one site, insufficient for the eight points off the
singletons even with six omissions. With three large cores
take the graph there on $s\ge11$ points with at most $s-4$
edges, adding two disjoint edges inside the padded block.
The independent set bound
$$
                   \frac{s^2}{3s-4}>4
$$
supplies a retained independent five-set. Fewer large cores
are impossible by (1).

For the last row and $t\ge4$, (1) leaves only the equality
case $N=13,t=4,H=7$ outside the point deletion. Suppress the
seven five-sets. At $t=3$ we have $H\ge4$ and total excess
over size two in the large cores at least ten. It remains to
consider $H=4,5,6$. In each case at least two of the large
cores have size at least four. We can suppress six names
using $6-H$ further pairs first, completing the first four
steps with triples, then taking two four-sets.

If these further pairs are unavailable the core sum is at
most $20+2+N-8$ for $H=4$, or $25+N-8$ for $H=5$,
against the required $3N-9$. Only $N=13,H=5$ at equality
survives. This would leave five names on just one site each
to color at least eight points off the singleton cores.
This proves the table.
