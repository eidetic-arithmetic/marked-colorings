# Two doubles off a point

**Jason Gray and Nick Etz** · Eidetic Arithmetic

Research draft with OpenAI Codex assistance in proof, verification and exposition.

## Three exceptions are necessary

Take three intersecting families of five-sets on twelve points.
Suppose every green member meets $ab$. On the ten points outside
$ab$, let $E$ be the four-sets with some green extension into $ab$
and $D$ those with both. If **at most two members of $D$ avoid
some point $x$**, at least **90** sites are missed.

Consequently a strict improvement with a transversal pair needs
[at least fourteen doubles](Merged-Pair.md#fourteen-doubles) with
**at least three avoiding each point**. After maximal extension
there can be [only one transversal pair in total](Two-Leaf.md#theorem).
The case of a pair with these dispersed doubles and the case
without any pair are still open.

## Tests with two exceptions

Fix $x$ with at most two doubles avoiding it, as in the hypothesis.
Assume at most 89 misses. Every green site meets $ab$, so a four-set
off $abx$ can extend into green only at $a$ or $b$. The multiple
rows of this triple are exactly the doubles avoiding $x$. By
[the one-exception theorem](Extra-Triple.md#the-theorem) there
must be at least two, hence exactly two, denoted by $F,G$. Every
member of $E$ meets every member of $D$, by choosing opposite
extensions if the two rows are disjoint. In particular $F,G$ meet.
Add all sites containing $ab$ to green. Use $T=abx$ in
[the triple test](Flexible-Triple.md#two-lists-carry-all-the-necessary-inequalities).
The two lists on the nine points $U$ outside $T$ are
$$
 H_0=\{t:x+t\in D\},\qquad K_0=\{A\in E:x\notin A\}.
$$
Thus $|D|=|H_0|+2$, and $F,G\in K_0$. Enlarge the two lists to a
maximal cross-intersecting pair $H,K$ with sizes $h,k$. We use the
enlargement only for upper bounds on counts.

For lists $I,J$ of triples and four-sets in $U$, test all bare
five-sets with demand one. Use these further demands on extensions
into $T$.

| Ordinary row | Demand |
|---|---:|
| $A=F,G$ | $1+1_{A\in J}$ |
| Four-set disjoint from at least one of $F,G$ | 3 |
| Other four-set $A$ | $2+1_{A\in J}$ |
| Triple disjoint from at least one of $F,G$ | 2 |
| Other triple $t$ | $1_{t\in I}$ |

A four-set disjoint from a double has no green single. On a
triple disjoint from a double neither of the two pair extensions
using $x$ can be green. As in [the cost of one exception](Extra-Triple.md#paying-for-the-exception),
the positive deficits after red and blue have total
$$
             C\le89+|H_0\cap I|+|K_0\cap J|
                \le89+|H\cap I|+|K\cap J|.                    \tag{1}
$$
The [slot graph](Flexible-Triple.md#different-representatives-of-one-slot)
bounds $C$ below. Refine each ordinary group by membership in
each exceptional row used in the test. This retains invariance of
the demands under all shifts in those groups.

With full lists the graph gives $C\ge145$ for each of the three
intersection sizes of $F,G$. Retaining just $F$ in the simultaneous
test with $J$ full and empty and $I$ full in both gives the
earlier lower bound 260. Restoring $G$ can decrease costs by at
most one per test, only at $G$. Thus
$$
                         h+k\ge56,\qquad 2h+k\ge80.             \tag{2}
$$

## A score one below the cut

Use the [25 patterns](Two-Leaf.md#the-short-list-of-inequalities)
numbered from zero. For each pattern with bound $w$, write
$S=|H\cap I|+|K\cap J|$. The [one-exception tests](Extra-Triple.md#the-same-cuts)
give $S\ge w-1$ by the same loss of one unit. To have $S=w-1$,
each of the following conditions is necessary.

1. The graph using neither row must allow cost below $89+w+2$.
2. The graph using just $F$ must allow cost below $89+w+1$,
   and likewise for $G$.
3. The graph using both must allow cost below $89+w$.

For pattern 0 there is a separate reason the score cannot be
one short. A zero score would put all of $H,K$ through the
specified point. This would include $F,G$ and put all doubles
through the point, contrary to the [flexible theorem](Flexible-Triple.md#the-result).

The checker uses the first two conditions to restrict both
exceptional rows at once, then needs just sixteen orbits of
the third test and the following count. An orbit under permutations
within the ordinary groups and interchange of $F,G$ is specified by
the unordered pair of group-count tags of $F,G$, the tag of their
intersection and its total size. These data give the sizes of
all four membership classes in each group and in the remainder.

## Changing the pivot

Suppose pattern 7 is one short at the singleton $y$ and
$F\cap G=\{y,z\}$. Then
$$
                        h+|\{A\in K:y\notin A\}|=25.           \tag{3}
$$
Use **the original green family** and change the third point
of $T$ from $x$ to $y$. Apply pattern 8 at the group $\{x,z\}$.
It takes all triples and the four-sets missing at least one of
$x,z$. Use the [ordinary flexible test](Flexible-Triple.md#two-lists-carry-all-the-necessary-inequalities)
and allow one unit for each double avoiding $y$. The triples
count the doubles through $y$, so the required inequality is
$$
        |D|+|\{A\in E:y\notin A,\ \{x,z\}\not\subseteq A\}|
                                  \ge44.                       \tag{4}
$$
The part of the second term avoiding $x$ lies in the term
of (3) involving $K$. Each other member is $x+t$ where $t$
avoids $y,z$ and meets both disjoint pairs
$F-\{y,z\}$ and $G-\{y,z\}$. On the seven available points
this gives at most
$$
                  \binom73-2\binom53+\binom33=16
$$
choices. Since $|D|\le h+2$, the left hand side of (4)
is at most $25+2+16=43$. This eliminates the placement.

## Exhaustion and replay

In the [eight-point reduction](Two-Leaf.md#reducing-to-69-pairs-on-eight-points),
$9(m+n)\ge6h+4k\ge272$ by (2), so $m+n\ge31$ and the same 69
pairs suffice. Use the [same generation of links](Two-Leaf.md#recovering-all-links)
with the pruning bounds $h\ge10$, $h+n\ge25$, $h+|P|\ge25$
and (2). Check all scores, then every intersecting pair
$F,G$ in $K$ surviving the restrictions from scores one short.
Every such pair is excluded by a certified two-row placement
or by (4).

Run [the checker](two_leaf.cpp) with GCC and assertions enabled.
The flexible mode includes the ordinary test for (4).

```sh
leancap-run g++ -std=c++17 -O3 -march=native -Wall -Wextra two_leaf.cpp -o /tmp/two_leaf
leancap-run /tmp/two_leaf --flexible
leancap-run /tmp/two_leaf --two-doubles
```

The two-double run checks 3,630,850 rooted nodes and tests 21,302
green pairs. Of these, 94 pass the numerical tests before locating
the doubles. The final loop checks 11,596 eligible placements,
using the change of pivot on 4,572 of them.
