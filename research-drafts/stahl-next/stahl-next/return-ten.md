# An eleventh point for the ten-point restriction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimal improvement below 27](two-loss.md#theorem) the
ordinary Hilton–Milner deletions leave **at least eleven points**,
with or without the smaller-trace constraints.

By the [center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers)
we need only exclude ten. Write $U$ for those ten points. There
are $o=n-10$ removed centers, $2\le o\le10$. On $U$ we have mass
$w=0$ or 1. When $w=1$ call the mark $x$. There may be one
Hilton–Milner class at $x$, with exception $A\subset U-x$ by the
[neighbor test](three-loss.md#what-survives-deletion). Write $j=1$
if so, and $j=0$ otherwise. The other $k=3+w-j$ classes are
regular, meaning diversity at least two on the original ground.

## What one center pays

Restore any removed point $y$ and its color. The $k$ regular
restrictions on $U+y$ have maximal regular completions by the
[diversity lemma](nonstar-ten.md#restriction-while-preserving-diversity).
First suppose the exception of $y$ is external, meeting a removed
point outside $U+y$. Enlarge its intersection with $U$ to a triple
$E$. Credit this color on all $y+T$ with $T$ meeting $E$. This
leaves ordinary demand on $U$ and on the 35 sets $y+T$ with $T$
outside $E$, plus the extra unit through $x$ if present. Allow
32 losses. In fact deleting all centers other than $y$ costs
at most [three exceptions](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers),
so the loss is at most 29. We will rule out this case for both weights.

We may then assume all exceptions are internal, so $o\le3$.
Write $E$ for the four-set exception at $y$. Credit that class as
above and also at $E$. Now there are 20 triples outside $E$, and
we allow only $26+o-1\le28$ losses. All demand through $y$ must be
met, since every other deleted color has its exception inside $U$
and all original loss avoids $y$.

When $j=1$, charge the four forced losses at $A-v+x$, capping
demand there at one. Subtract the known class of size 101. The
remaining demands are nonnegative. The [palette equality at an
internal exception](returning-centers.md#what-an-exception-requires)
excludes $E=A$. If $x\in E$ we also exclude $|E\cap A|=1,3$
by the [same neighbor argument](returning-centers.md#nine-points-with-a-marked-hiltonmilner-center)
as at nine. In the external case no such test is made. The orbits
are specified by $x\in E$ when marked, and by $|E\cap A|$ when
$j=1$.

| Exception | Units before handling $A$ | Required gain of regulars |
|---|---|---|
| External | $245+120w$ | $213+120w-101j$ |
| Internal | $229+120w$ | $201+120w-101j$ |

## Large classes

Use [the eleven-point catalog](eleven.md#all-large-nonstars) down
to 67. The larger side of a transversal pair still has size at
least $\lceil(67-36)/2\rceil=16$. For a transversal triple the
largest $h(P)$ is at least $\lceil(67-8)/3\rceil=20$ so $|P|\ge13$
still holds. Test the other two sides against $59-h(P)$. There
are three more representatives, all of size 67 with a transversal
pair. Use only sizes through 92, excluding the Hilton–Milner type.

## No mark

For an internal exception each of the three regular colors has
a member missing $E+y$. Indeed only the color at $y$ pays at $E$.
If every member of another color missing $y$ meets $E$, transfer
$E$ to that color and replace the class at $y$ by its star, as in
[ordered repair](center-loss.md#a-forced-loss-at-each-neighbor).
This also [preserves smaller traces](three-loss.md#theorem).
Intersect such a witness with $U-E$ and extend it arbitrarily to
a four-set $W$ there. Every actual member of the restriction on
$U+y$ must meet $W$. Thus a maximal regular completion **clipped
to meet $W$** still contains the actual restriction.

Choose one of the three classes supplying at least a third of the
required gain, 71 or 67. In the internal case try every $W$ after
placing the completion. Within that placement ignore repeated
residual masks. On the residual sites use
[two-color deletion](eleven.md#finishing-with-two-unrestricted-colors).
If it succeeds, try every unordered pair of witnesses for the last
two colors, allowing repeats. A site missing both is a loss, one
meeting just one witness gets a singleton list.

| Exception | Graphs | Pass without final witnesses | Pass all tests |
|---|---|---|---|
| External | 375 | 0 | 0 |
| Internal | 1,668 | 1 | 0 |

## One mark

Choose completions successively by largest gain on current positive
demand, breaking ties by largest gain away from $x$. The next
gain must be at least the remaining target divided by the number
of colors left. Test every later placement against the earlier
scores. Use [single and pair degree bounds](one-eleven.md#bounds-during-placement)
and transposition cells fixing $x,y,E,A$ and each earlier placement.

With one color left, first require every remaining unit through
$y$ in the internal case. A double demand or two disjoint mandatory
sites are impossible. Exclude all sites disjoint from one of these
mandatory sites. On the eligible positive support use
[vertex cover](marked-ten.md#one-and-two-units) to test whether
one intersecting family can reach the target. For any survivor
also place an actual maximal regular completion, still requiring
the mandatory sites. The program checks that every catalog lookup
requires gain at least 67.

| Exception | $j$ | Prefix counts down to one color left | Graph tests | Pass graph test |
|---|---|---|---|---|
| External | 1 | 7 → 4,771 → 1,138 | 1,138 | 0 |
| External | 0 | 2 → 229 → 64,794 → 2,256 | 2,256 | 0 |
| Internal | 1 | 6 → 11,633 → 12,382 | 0 | 0 |
| Internal | 0 | 2 → 801 → 446,723 → 78,021 | 29 | 1 |

In the last row the one surviving prefix admits no regular last
class with the required gain and mandatory sites. This excludes
ten for both weights.

Run `leancap-run bash replay-return-ten.sh` in this folder.
[return_ten.cpp](return_ten.cpp) checks the two tables using
[regular.hpp](regular.hpp) for placements.
