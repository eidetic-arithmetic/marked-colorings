# The exact loss on ten points with arbitrary marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $e_i$ be nonnegative integers on ten points, $W=\sum_i e_i$,
and $c(S)$ the number of families containing $S$ in a list of
$3+W$ intersecting families of four-sets. Then
$$
 \min\sum_{|S|=4}(1+e(S)-c(S))_+=27.
$$
The minimum is over all such lists, allowing repetitions. In particular
the price $10q-6+W$ at fold $4q-3$ with these extra marks survives
any 26 incidence losses, and 27 well-chosen losses save a name.
For this specialization add $q-1$ to every weight.

Three majority classes on disjoint triples miss just the 27 choices
of one point per triple and the remaining point. Add $e_i$ full stars
at $i$ for equality. The lower bound uses the [unmarked ten-point
theorem](six.md#one-transversal-pair-and-the-unrestricted-ten-point-theorem),
the [nine-point lower bounds](marked-nine.md#theorem)
and the exact finite calculation in [marked_small.cpp](marked_small.cpp).

Suppose a loss of at most 26 is possible, with $W$ least. Then $W>0$.
A star-contained color can be filled to a star. At a marked center
consume one mark and remove the color. At an unmarked center restrict
away from the center and remove the color, giving $2+W$ colors at nine
points. Both operations contradict the lower bounds or minimality.
Enlarge each class to a maximal intersecting family. Each has size at
most 75 by Hilton–Milner. Thus
$$
 210+84W-26\le75(3+W),\qquad W\le4.
$$

## Selecting a color by the number of memberships it still supplies

At any stage let $d$ be the remaining demand, clipped at zero, $s$ its
sum, and $j$ the number of colors left. In a successful completion
**some** remaining color contains at least
$$
 k=\left\lceil (s-26)/j\right\rceil
$$
sets in the support of $d$. Indeed the sum of the support intersections
is at least the total service credited to the remaining colors. Try
every such color, subtract one on its members, clip and repeat.
The colors may be reordered after each step. Maximality applies to the
original families, including their members at sites already paid for.

At $k\ge62$ the [Frankl–Wang bound](six.md#the-capacity-coincidence)
forces a transversal pair. This is what makes the recursion small.
Choosing an arbitrary color of large total size would lose the cutoff
after the first step. The only state needed for reordering is the
**entire residual demand vector** up to point permutations. In particular
the method applies when two units sit on one point.

### Generating the large families

For a transversal $a,b$ take every set containing both. On the remaining
eight points let $P,Q$ be the triple traces at just $a$ and just $b$,
respectively. Both are nonempty. Writing $I(X)$ for the triples meeting
every triple in $X$, maximality gives $Q=I(P)$ and $P=I(Q)$.
Conversely these conditions suffice since all 28 both-endpoint sets
are present, ruling out every outer set. Orient the pair so $|P|\le|Q|$.
We need $|P|+|Q|\ge34$.

Start with $P$ empty and $Q$ full. Adjoin a triple $x$ to $P$ by
replacing $Q$ with $B=Q\cap I(\{x\})$ and $P$ with $A=I(B)$.
Require $x$ to be the least newly introduced triple, in increasing
bit-mask order, and make these choices increasingly. To reach any
specified final pair choose the least missing triple of its first side.
The updated second side still contains the target second side, so
the closure adds only target triples. Thus the ordering is exhaustive.
Stop a branch when $|P|>|Q|$ or $|Q|<17$, since $P$ grows and $Q$
shrinks. The 38,760 link pairs give the following counts after placing
both orientations at all pairs of points and discarding duplicate families.

| Size | 75 | 70 | 68 | 67 | 66 | 65 | 63 | 62 |
|---|---|---|---|---|---|---|---|---|
| Families | 1,260 | 13,560 | 16,800 | 37,800 | 25,200 | 221,760 | 1,096,200 | 655,200 |

All other sizes above 61 have count zero. Every family above 70
has just one exception to a star, as checked during generation.

## One and two units

For $W=1$ start with one mark. For $W=2$ start with both possible
partitions. Store the sets needing at least one, two and three units.
The function `pay` updates these three layers simultaneously. Sort
the points by increasing sum of demands through them, breaking ties
by label, and relabel every layer. Only equal results are identified.
No completeness property of the symmetry reduction is needed.

As long as $j\ge3$ the cutoff is at least 65, by subtracting at most
75 per earlier color. With two colors left, discard any state having a
nine-set on which at most three four-sets need nothing. Even ignoring
multiplicities, two colors miss [at least 30](six.md#nine-points-without-any-class-restriction)
on the nine-set. For every remaining state with cutoff below 62
the checker finds eight points with demand at least 97. Two colors
supply at most 70 there by complementarity. In every other state use
the same large-family enumeration for the penultimate color.

For the last color charge all remaining units beyond one per occupied
site. To pay the rest, the unserved sites must cover every disjointness
edge on the support. The function `can_delete` first packs disjoint
edges, each requiring one deletion. If that bound is insufficient,
either delete a vertex of maximum degree or keep it and delete all
its neighbors. The edge-free case requires no further loss. This test
allows an arbitrary last family.

| Weight | Successive counts through two colors left | Discarded on eight or nine points | Last-color tests |
|---|---|---|---|
| 1 | 1 → 28 → 10,239 | 4,080 | 480,497 |
| 2 | 2 → 8 → 775 → 228,181 | 92,679 | 1,024,300 |

Every last-color test fails within the remaining budget.

## Three and four units

At weight four the seven families must supply at least 520
memberships. At most one has size at most 70. At weight three
the six families must supply at least 436, so at most two have
size at most 70.

Replace $h$ size-75 families by their stars at a cost of at most
$h$ additional losses. Let $x_i$ be the resulting star multiplicity
minus $e_i$. The other $j$ families now face demand $(1-x(S))_+$
and $\sum_i x_i=3-j$.

* If $j=1$, the two largest entries sum to at least two by integrality.
  On the remaining eight points each complementary pair needs at least
  two memberships. Thus there are at least 35 losses, exceeding $26+h$
  even for $h=6$. This settles weight four and the case of five or
  more size-75 families at weight three.
* Otherwise $W=3$, $h=4$, $j=2$. If the two largest entries sum
  to at least two, every complementary pair on the other eight
  needs at least three, again impossible. In the remaining case
  the largest entry is one and the other nine are zero. Indeed the
  second entry is nonpositive and the total is one. A negative
  second entry would force the two largest to sum to more than one.
  On the nine zeros the two remaining families must cover at least
  $126-26-4=96$ distinct sets. They have sizes at most 70 and
  combined size at least $436-300=136$, so both have size at least
  66. The maximum union of two such families on nine points is **93**.
  The function `projections` relabels the first family by degree
  (17 representatives), tries every labeled second family in range
  and omits each of the ten points in turn.

This completes the proof for all weights.

## Replay

Run `bash replay27.sh` in this folder for the chain including the earlier
unmarked argument. For the two marked calculations use GNU C++17 with
assertions enabled.

```bash
g++ -std=c++17 -O3 -march=native -Wall -Wextra marked_small.cpp -o /tmp/marked_small
/tmp/marked_small unmarked
/tmp/marked_small
```

The first call gives the [direct unmarked proof](six.md#direct-proof-by-testing-whole-complements).
The second does nine and the marked calculations at ten.
The calculation uses no external solver. Its extremal inputs and the reductions
above are written proofs. The [eleven-point proof](eleven.md#theorem)
extends the generation to transversal triples and finishes with
two unrestricted colors. Run `/tmp/marked_small boundary` for the
[stronger ten-point bounds](nonstar-ten.md#theorem) when every
color has empty total intersection.
