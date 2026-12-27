# At least 82 uncovered five-sets

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## Theorem

Three intersecting families of five-sets on twelve points
cover at most **710 of the 792** sites. Equivalently a proper
partial three-coloring in the disjointness graph misses at least
**82** sites. The [construction missing 90](Odd-Split.md#a-sharp-loss-on-a-single-layer)
leaves eight between the bounds. The conclusion is for ordinary
coverage. The marked incidence problem is separate.

## Reduction and exclusions

Suppose the total number of misses $L$ is at most 81. Give
each covered site just one of its available colors. Choose
a perfect matching $M$ minimizing the number $m_M$ of misses
retained, meaning those containing no full pair of $M$.
By the [nineteen-retained exclusion](Witt-Period.md#excluding-nineteen-on-every-matching)
we have $m_M\le18$. Thus the [entire palette enumeration](Eighteen-On-Cube.md#reduction),
including the argument for restoring a second empty palette,
applies unchanged. Only the extension tests involve the larger
budget. The forced cost $c$ can be smaller than $m_M$.

At every root use [the outside tests](Eighteen-On-Cube.md#excluding-every-extension),
with $81$ throughout in place of $78$ and the same upper
bound $18$ on the retained losses. In particular the
[simultaneous matching bound](Simultaneous-Pairings.md#the-signed-counts)
leaves slack $24\cdot81-99c-3W(F)-S(F)$ before charging 54
for each additional loss on the cube. Use the first-omitted
[partition of the witness alternatives](Cube-Prices.md#a-partition-of-missed-witnesses).

If a packing fails or a call limit interrupts even one child,
discard the **whole root proof**. The [restart code](cube_82.hpp)
does the following.

1. If the labels ignore a coordinate use the
   [five-coordinate bound of 90](Five-Axes.md#the-theorem).
   It applies to these palettes because $M$ is minimizing.
2. Otherwise restart with no deleted or confirmed witnesses.
   Recompute the masks and allow more calls. When a packing
   fails to give a bound or a branch, try up to 24 signed
   permutations of the coordinates, transporting both witness
   sets and restoring them afterwards.
3. If this also fails, use only a fresh integer inequality on
   the original assignment. A failed search by itself gives
   no exclusion.

## The final inequalities

The [720 integer tables](cube_82.txt.xz) use the
[price format and derivation](Cube-Prices.md#averaging-before-using-the-restrictions).
Each fixes all six coordinates. No averaging is needed.
In addition to disjoint-pair rows and matching comparisons
there is one further row type, written as a letter T and a
positive integer $w$. It adds $w(m_M-18)$, nonpositive by
the reduction. Explicitly, for scale $D>0$ the expression
\[
 DL+\sum a_{sti}(y_{si}+y_{ti}-1)
       +\sum_N b_N(m_M-m_N)+ w(m_M-18)
\]
is at most $DL$, with $y_{si}$ indicating color $i$ on site
$s$. Every coefficient outside the parentheses is nonnegative.
The [reader](cube_prices.hpp) verifies these conditions including
the disjointness of each indicated pair. It minimizes the
expression separately at each site over a miss or an allowed
color. This lower bound on $DL$ exceeding $81D$ excludes
the entire root, allowing every pattern of further deletions.
The scale and multipliers are bounded respectively by $10^6$
and $10^7$, with at most 5,000 rows per table. Even summing
absolute contributions over all sites and multiplying by eight
fits signed 64-bit arithmetic. The ceilings on multipliers are
checked. No linear optimizer is needed to replay the proof.

## Replay

The three separate passes and the combined replay agreed on
every count below. The combined run at `9ca553a2f` used the
checker and tables from `4e86d97ea`, with an optional restart
reader. It started at the first root and ran to completion
without a restart file. The assertions passed.

| Test | Count |
|---|---:|
| Normalized assignments, including all descendants of odd prefixes | 410,920,755 |
| Two empty palettes | 0 |
| Roots left after the first pass with a 32-call limit | 17,914 |
| Removed by the five-coordinate theorem | 86 |
| Roots closed by the longer packing search | 16,623 |
| Left after the 800-call search | 1,205 |
| Excluded by the integer tables | 1,205 |
| Unresolved | **0** |

The longer pass made 2,972,694 visits including cutoff calls
and tried 1,792 alternative orders. The 720 tables contain
690,084 disjoint-pair rows, 8,444 matching comparisons and
562 retained-loss rows. Each table was used. The three passes
together exclude every assignment.

The combined [checker](cube_extension.cpp) performs the passes
one root at a time. Use GNU C++17 with assertions enabled in
this directory. It also uses the original [short table](cube_prices.txt)
during the packing searches.

~~~sh
g++ -O3 -std=c++17 -march=native -Wall -Wextra -DPROVE_82 cube_extension.cpp -o /tmp/cube82
leancap-run bash -o pipefail -c 'xz -dc cube_82.txt.xz | /tmp/cube82'
~~~

The assertions require the root and restart counts above, no
two-empty restoration, all 720 tables and no unresolved root.
