# Four weighted columns outside an eight-point path

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a path on eight points $U$ and four further points $X$.
The points of $X$ have nonnegative integral weights bounded
by a permutation of $(2,1,1,1)$, of sum $h$. Keep just the
five-sets $S\subseteq U\cup X$ whose $U$-part is independent on
the path. Give each demand $1+e(S\cap X)$.

The exact price is **$h+4$**. In particular the matching on
the eight points can be replaced by *seven* forbidden edges
forming a path. There is no restriction on which points of $X$
occur together. One can also use any disjoint union of paths on
the eight points, by joining them end to end.

The upper bound uses stars at three points and one color on
all five-sets of the remaining nine points. Add $h$ weight stars.
For the lower bound add stars to reach $(2,1,1,1)$ so it suffices
to exclude eight names.

## Replay

Run [the checker](lower16_path.py) with python-sat 1.9.dev27.

~~~bash
leancap-run python3 -B lower16_path.py
~~~

Generate nonempty independent sets of the path by their first
chosen point, continuing only after its successor. At sizes
one through four their numbers are $8,21,20,5$ respectively.
There are none of size five, so every site is mixed. Adjoin
all ways of completing each set to size five from $X$. This gives
$$
                   8+4\cdot21+6\cdot20+4\cdot5=232
$$
sites. Use the [eight-name encoding and propagation check](Lower-Split.md#finite-proof)
from [lower16_split.py](lower16_split.py). At two disjoint
sites of largest total demand, trim and fix the names to two
successive intervals. Elsewhere require each $(9-d)$-subset of
names to be hit at a site of demand $d$. Forbid common names on
disjoint sites. The resulting 15,784 clauses are inconsistent.
The replay checks 141,281 additions, retaining each inferred
clause after verifying it by unit propagation under its negation.

## Using the path

In any attempted cover, fix a collection of $h+3$ names. If
$1+e(S\cap X)$ of those names are required on every mixed site
whose trace is contained in one of the following nine rows, the
theorem gives a contradiction. The row labels are the successive
positions of the path.
$$
 \begin{array}{ccccc}
  1357&1358&1368&1468&2468\\
  147&247&257&258&
 \end{array}
$$
Here one must use **all maximal independent traces**, including
the triples. The four-sets run from one alternating choice to
the other by single changes. The remaining maximal traces are
the independent triples which cannot be extended within the path.
