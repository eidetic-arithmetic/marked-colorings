# Keeping the same color through six outstanding pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A crossing between complementary transversals

On $2r$ points in $r$ pairs, color the $r$-sets with two colors.
Assume only that the transversals have checkerboard colors, meaning
that changing the choice in any one pair changes the color.

**Lemma.** For $r=2,4,6$ there is a monochromatic Johnson geodesic
between complementary transversals. One may specify which point of
**one** pair is present at the start, by reversing the path if needed.

As in [joining independent changes](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality),
for each pair of directions $e=ij$ choose a way of taking both
points of one pair and neither of the other. Call this temporarily
mixing $e$. Write $m_e(x)$ for the resulting color with all other
choices as at the transversal $x$. It is independent of $x_i,x_j$.
The diagonal in directions $e$ at $x$ works if $m_e(x)=h(x)$.
Exactly half of the transversals satisfy this for each $e$. This
proves the lemma for two pairs.

For four pairs take complementary direction pairs $e,f$. If the
diagonal in $e$ at $x$ and then that in $f$ at $x^e$ never work
together, the two tests are complements since each works half the
time. Thus $m_e(x)$ and $m_f(x^e)$ always differ. They use disjoint
variables, so each is constant. Start with a transversal of color
$m_e$. Mix $e$, flip the other two directions one at a time and
finish the exchange of $e$. Each of the three mixed states has the
required color. Each point is used once.

## Six pairs

Use the same two types of paths on each four-face. For a direction
pair $e$ let $D(x,e)$ mean $m_e(x)=h(x)$. It is one bit per square,
negated when changing the parity of $x$. For each four-set $S$ of
directions and transversal $x$ let $Y(x,S)=Y(x^S,S)$ mean there is
a monochromatic geodesic between those transversals using $S$.
For each ordered decomposition $S=e\sqcup f$ impose
$$
 \begin{aligned}
 D(x,e)\land D(x^e,f)&\ \Longrightarrow\ Y(x,S),\\
 D(x,e)\land\neg D(x^a,e)\land D(x^f,e)&\
        \Longrightarrow\ Y(x,S)\quad(a\in f).
 \end{aligned}
$$
The second line uses the path staying mixed in $e$ during the two
other flips. The negation compensates for the opposite checkerboard
color after one of them. For each $S,x$ forbid
$$
                   Y(x,S)\land D(x,S^c).
$$
Indeed use the four-direction path from $x^S$ to $x$ and then the
remaining diagonal. The [generator](even_mixed.py) uses one
orientation per four-direction path and both orientations at the
last test. The 720 variables and 9,600 clauses are inconsistent,
as verified by ordered reverse unit propagation.

## From component parity to actual paths

Consider the
[balanced product of $g$ blocks](Quadratic-Sections.md#products-of-balanced-layers)
with a coloring quadratic on all its matching cubes. Allow the
coloring outside the product to be arbitrary. Take $g\le7$.
For each value $p$ attained by $D(X)=h(X)+h(X^c)$ on the product,
there is a shortest path to a complement with **exactly $p$
changes** starting and ending in the product. The path may leave
the product.

Use the optimized matching and
[charge to distinct blocks](Quadratic-Sections.md#charging-components-to-distinct-blocks).
On the components with constant complement difference, let $r$ be
the number having odd difference. Choose zero changes in all the
others where possible. If $r\equiv p\bmod 2$, apply the
[independent orientation construction](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality)
with these $r$ components. For odd $r$ use the
[seven-direction theorem](Mixed-Diagonals.md#seven-directions).
For even $r$ use the lemma above, with nothing to do at $r=0$.

If $r\not\equiv p\bmod 2$, then $D$ varies. Choose one component
with an odd-degree vertex. The
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
allows one change in this component and zero in every other
component of this kind. Pause its path immediately before its
change. Bring the other components to their last, independently
orientable changes as before. These $r+1$ pairs form a
checkerboard cube, since flipping the paused pair reverses its
component color with the other choices in that component fixed.
Here $r+1\le g$, because this component too was charged to a block.
Use the appropriate even or odd result, reversing the crossing if
needed to start with the prescribed orientation of the paused pair.
Then complete the paused path. The components add modulo two on
the matching cube, so all exchanges before and after this crossing
preserve color.

## Replay

Use CaDiCaL with text LRAT output. Exit status 20 denotes
unsatisfiability. The [independent checker](square_rup.cpp) verifies
the ordered inferences from the generated clauses.

~~~sh
python3 -B even_mixed.py > /tmp/even-mixed.cnf
cadical --plain --lrat --no-binary -q /tmp/even-mixed.cnf /tmp/even-mixed.lrat
g++ -O3 -std=c++17 square_rup.cpp -o /tmp/even-mixed-rup
/tmp/even-mixed-rup /tmp/even-mixed.cnf /tmp/even-mixed.lrat
# verified 195 RUP inferences
~~~
