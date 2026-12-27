# Following displaced colors around a rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Alternating pairs](rainbow-pairs.md#general-hypotheses) ·
[Descent in the middle layer](Johnson-Descent.md#an-exact-bound-from-descent)

## A test at every rank and order

Let $k\ge2$, $m\ge2k$, $p=m-2k+2$, $d\ge1$. We use the
$k$-subsets of $[m]$ as sites. Suppose
$$
                W+2d+p-3
$$
intersecting families of sites meet demand $d+e(S)$, with
nonnegative integral weights $e_i$ of sum $W$ and
$e(S)=\sum_{i\in S} e_i$. The families have distinct names.
For $d\le k$ this is a saving of one from the usual construction
by [two-name descent](Stahl-Five.md#one-demand-suffices) from the
natural $k$-fold coloring, with the $W$ stars added.

Assign $e_i$ names to point $i$, disjointly and **arbitrarily**.
There are $2d+p-3$ free names. Write $f(S)$ for the number of free
names present at $S$. Call a use of an assigned name away from its
point a displacement, and write
$$
           D=\{S:f(S)<d\},\qquad L=\{S:f(S)\le d\}.
$$
Every member of $D$ has a displacement. At any member of $L$,
the number of displacements is at least the number of absent names
assigned to points of the site. This counts names, even at a point
of large weight.

**Either two members of $D$ are disjoint or the following holds.**
There are disjoint $(k-1)$-sets $A,B$, with remaining points $R$,
and an $x\in R$, such that

* $A+x,B+x$ are in $D$, and $A+i,B+i$ are in $L\setminus D$
  for every $i\in R-x$.
* On these $2p$ sites every displaced name forces a displacement
  on the other side. More precisely, if it occurs on $A+i$ and
  is assigned to $j\notin A+i$, **every** $B+h$ containing $j$
  with $h\ne i$ lacks that name and has a displacement. At least
  one such $h$ exists. The same applies with the sides exchanged.
* If $p>2$, names assigned in $R$ contribute at least two uses
  beyond their combined allowance of $2\sum_{i\in R} e_i$. In
  particular one of these names occurs on at least three sites
  of the same side.

In this second alternative one can take $A,B$ interlacing in
**any prescribed linear order**, or take them at the start of
a path to $B,A$ by single exchanges with the conclusions true
throughout (the index $x$ may change).

Consequently, with no hypothesis on the free lists, **some two
disjoint sites in $L$ have displacements**. When $D$ is
intersecting, one can start with a member of $D$ and follow
displacements indefinitely in a finite set, passing at each
step to a disjoint site containing the point of the last
displaced name. This gives a directed cycle, possibly of length
two. For an exact price criterion it suffices that $D$ be
intersecting and the directed graph of such steps on $L$ be
acyclic.

## Keeping one unit of surplus

Assume $D$ is intersecting. On the free lists alone apply
$d-1$ two-name descents. At each step delete two fixed names.
From a list containing neither drop its least element if any.
At a list containing both insert the least surviving name missing
there if possible. A disjoint site using an inserted name must
have contained neither deleted name and no smaller surviving
name, so it drops that name. Two sites making insertions cannot
be disjoint. Thus the lists remain proper even at the empty and
full lists. If the new ground has size $a$, a list of size $t$
retains at least $\min(a,\max(0,t-1))$ entries.

There are $p-1$ names left. Every site off $D$ keeps at least
one, and for $p\ge3$ every site off $L$ keeps at least two.
Give all of $D$ a new color and choose a surviving name at
each other site. This is a proper $p$-coloring. Apply the
[rainbow pair theorem](rainbow-pairs.md#general-hypotheses)
for optimal ordinary colorings. The new color occurs on a
common index $x$ of each rainbow pair. Every other site
$A+i$ on the pair has at most one surviving free name, since
the disjoint $B+h$ for $h\ne i$ use all other colors. Likewise
on the other side. For $p\ge3$ this proves the first assertion.
For $p=2$ the original saving is already impossible by summing
the demands on complementary sites.

A point outside $A+i$ lies in $B$ or in $R-i$. In either case
some $B+h$ with $h\ne i$ contains it. Disjointness and the
defining inequality on $L$ prove the second assertion. Finally
any one name used on both sides is confined to one common index.
Every name therefore has at most $p$ uses. The total required
from assigned names on the two sides is at least
$$
               p(e(A)+e(B))+2e(R)+2 .
$$
Even allowing every name assigned in $A\cup B$ all $p$ uses
gives the claimed excess in $R$. All arguments apply to every
rainbow pair of the chosen coloring, so the interlacing and
reversal conclusions follow too.

## Two errors on a single exchange

Take $m=2k+2$. Extend the assigned families to the middle
$(k+1)$-sets, preserving inclusion and disjointness, for example
by [maximal extension](Cut-Paths.md#an-integer-inequality-on-every-path).
Measure errors there against the indicator of the assigned point.
Then **on some exchange $X\leftrightarrow Y$ there are at least
two errors in the moving points' lists, summed over both ends**.
No condition on changes of free names or of nonmoving lists is
needed.

In fact there are two specific possibilities.

1. At one middle set, a name assigned inside is absent and
   a name assigned outside is present. Exchange those two points.
2. On a single exchange two distinct moving names are constant,
   one present at both ends and one absent at both ends. They
   can even belong to the same list.

Take disjoint $S,T$ in $L$ having displacements, with respective
names $a,b$ assigned to $i,j$. If $i\in T$, enlarge $T$ by
one of the two spare points avoiding $j$. This set lacks $a$
by disjointness from $S$ and contains $b$, giving case 1.
Similarly for $j\in S$. Otherwise both assigned points are
spares. Exchange the two possible enlargements of $S$ by one
spare. Both contain $a$ and lack $b$, giving case 2.

Thus if errors never mix signs, there must be disjoint members
of $D$ by the forced step in the rainbow alternative. In fact
all displacements on **each such pair** belong to one and the
same spare point. For distinct spare points the enlargement
$S+j$ already gives case 1. In particular forbidding mixed
signs suffices for weights in $\{0,1\}$, or whenever at each point
the displaced parts of its assigned families have intersecting
union.

This applies to actual occurrences on sites. In contrast, the
[abstract label bound](Johnson-Descent.md#an-exact-bound-from-descent)
has no site or monotonicity hypothesis and also applies to signed
indicators. The open case for the present test has either genuinely
mixed errors or a point with two names used on disjoint sites
away from that point.
