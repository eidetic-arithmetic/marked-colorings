# Seven ordinary points with three marks at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Give fourteen points nonnegative integral weights of total $W$,
supported on three designated points $M$. Suppose $5+W$ names
supply $1+e(S)$ on the five-sets, with disjoint palettes on disjoint
sets. Choose a single name on each five-set of the other eleven
points $U$. Then **every seven ordinary points see at most three
chosen names**. Together with the [component theorem](chain-eleven.md#consequence-for-three-marks-at-fourteen),
the least number of ordinary points seeing four names must be eight.

A ground sees the chosen names on the ordinary five-sets it
contains. For the proof keep just those choices on ordinary sets
and keep the palettes of all marked sets.

## The six pairs of outside ordinary points

Every nine points $B$ use at most $4+e(B)$ names on all their
five-sets by the demand on the complement. Suppose seven ordinary
points $D$ see four names $C$. Put $H=U-D$, of size four.
A five-set with no name of $C$ is an exception. It uses at least
three points of $H\cup M$. Otherwise it fits together with $D$
on nine points containing no further marks, and its demand on
top of the four names is too high.

Every cyclic order has two disjoint stable exceptions. If not,
choose a name from $C$ wherever possible on the stable sets and
give the exceptions one common fifth name, contrary to Schrijver's
theorem. The two exceptions cannot together contain all of $M$.
That would take at least $W+2$ names outside $C$ with only $W+1$
available. Hence they take exactly three outside points each,
including all four points of $H$ between them.

For any pair $R\subset H$ and point $v\in D$ put $v$ followed
by $H$ consecutively with $R$ first and third in $H$. The two
exceptions alternate on $H$. The one containing $R$ therefore
avoids $v$ and contains a single mark $i$. On
$(D-v)\cup R\cup\{i\}$ its demand leaves room for at most three
names of $C$. In particular
$$
       (D-v)\cup R\quad\text{misses some }w_R(v)\in C .
$$
Assign one such missing name for every pair and point. With two
marks, a [stronger argument](two-fourteen.md#projection-on-five-actual-names)
forces one exception to be ordinary. Here two exceptional sets with
different single marks may fit outside $C$.

## A test involving only ordinary sets

All ordinary sets using at most two points of $H$ take a name
in $C$. On $D\cup R$ any set of name $c$ must contain its whole
block $\{v:w_R(v)=c\}$. In particular at most three blocks of
each word are nonempty. Otherwise take one point from each,
leaving three points of $D$ which with $R$ have no possible name.

At each point $v$ in $D$ collect the names assigned to it in any
of the six words. These seven lists obey the following rules.

* They are nonempty. Two lists together cannot contain all four
  names because the remaining five points have a name of their
  own.
* For each name there is an omitted pair of points whose lists
  both avoid it. The four pairs can be chosen distinct, by taking
  the complements of four witnesses in $D$.

These conditions are preserved by shrinking lists subject to
nonemptiness. It suffices to take maximal systems of lists and
then all their words with at most three nonempty blocks.
[seven_traces.py](seven_traces.py) sorts the lists, takes one
representative under the 24 permutations of $C$, uses Hall's
condition for the four witnesses and tests maximality by adding
one name. There are 21 systems and at most 192 words in any one.

For each system test the following necessary conditions.

1. Place two words on complementary pairs of $H$ and one further
   word on any crossing pair. **At most one name can have two
   common assigned points in all three words.** Indeed order $H$
   consecutively so that its three nonconsecutive pairs are just
   those three pairs. They occupy positions $13,24,14$. With
   two such names prescribe their two disjoint pairs of assigned
   points consecutively in $D$ too. Every stable ordinary set fits
   in one of the three windows $D\cup R$, so both names disappear
   on the stable sets. That leaves two when Schrijver requires
   three at eleven.
2. For each ordinary five-set with one or two points in $H$, start
   with the four names and require the block condition from every
   placed word whose window contains it. Whenever a name is forced
   at a singleton list, remove it from every disjoint set. An empty
   list rules out the placement.
3. In the remaining placements use the forced ordinary colors
   alone. Fix a triple $J\subset C$. Keep the triples and
   four-sets in $U$ whose complements see all three names of
   $J$ among the forced colors. Join opposite sizes when disjoint.
   **No component can contain two disjoint four-sets.**

For the last assertion put $P_i(A)$ equal to the palette at the
four-set $A$ plus the marked point $i$, and $K_i(B)$ equal to the
complement of the palette at the triple $B$ plus the other two
marked points. On an edge,
$$
 P_i(A)\subseteq K_i(B)\setminus J,\qquad
 |P_i(A)|\ge 1+e_i,\qquad |K_i(B)|\le 4+e_i,\qquad J\subseteq K_i(B).
$$
Hence equality holds in the inclusion. Carry the **same** $J$
throughout a component. At two disjoint four-sets in it the three
marked palettes would agree respectively. Extending by different
marks makes these three palettes pairwise disjoint. Their total
size is at least $W+3$ and only $W+2$ names lie outside $J$.

## Exhaustion

Run `leancap-run bash replay-seven-traces.sh`. The
[checker](seven_traces.cpp) represents a site by its one or two
points in $H$ and an index among the 35 triples of $D$. With two
outside points use the triple itself, with one use its complement.
Thus only complementary outside pairs require testing disjoint
triples. Between a pair and a disjoint singleton the indices must
coincide. There are no disjoint sites with just one outside point
each.

An unordered pair of words on opposite edges of $H$ gives a split.
Apply list propagation to each split and to its extensions by
one crossing edge, using the first test as well. Permuting the
two ends within each opposite edge makes all four crossing
positions equivalent. A pair of splits is compatible only if
both words of either are possible crossings of the other.

Take unordered triples of pairwise compatible splits, allowing
repetition. Permutations of the four points realize every
permutation of the three splits. After ordering the splits one
may orient the first two arbitrarily, since the four permutations
fixing the three splits realize all four choices. Try both
orientations of the last split. On each such placement apply
list propagation with all six words and then the component test,
once for each choice of omitted color.

In total there are 765 words, 2989 splits with a possible crossing
and 1,262,388 compatible triples, counting separately across the
21 systems. Both orientations are counted even when they coincide.
Of these placements 2,493,414 reach the component test and
**all give disjoint four-sets in one component**. This proves the
theorem. The check does not invoke a Boolean solver.

## Exchanges from eight points

Suppose eight ordinary points $D$ see four names $C$. Now
$H=U-D$ has three points. For $a\in H$ put
$$
 J_a=\{v\in D: D-v+a\text{ sees four names}\}.
$$
They are necessarily the same four names by the bound on nine
points. **Either every $J_a$ has size at most one, or only one
of them is nonempty.** This part uses no calculation.

Each exception uses at least two outside points. If it uses exactly
two, one of them $a\in H$, it contains all of $J_a$. Indeed if
it avoided $v\in J_a$, it would fit with $D-v+a$ on nine points
with the same marks as the exception, which is impossible.

Suppose $J_a$ contains a pair and $J_b$ contains $v$, for distinct
$a,b$. Put $H$ consecutively with $a$ in the middle and $b$
next to $v$ at one end. Prescribe the indicated pair of $J_a$
consecutively too. These edges form paths even when $v$ is an
endpoint of the pair. No stable exception with two outside points
can use $a$ or $b$.

In the disjoint stable pair there can be no ordinary exception.
It would use the two ends of $H$, including $b$. Thus each uses
one distinct mark, since together they must miss a mark. If each
uses one point of $H$, one uses $a$ or $b$. If they split $H$
two and one, the singleton side uses $a$. Both alternatives
contradict the prescriptions.

Equivalently take the triples complementary in $U$ to eight-sets
seeing four names. If a pair has degree at least three in this
triple system, every triple through it has its other two pairs of
degree one. A word at either of the two outside points with
$|J_a|\le1$ can be recorded on seven points by taking a missing
name on each $D-v+a$ with $v$ outside the possible exception.
Again it has at most three nonempty blocks, since the other four
points of $D$ with $a$ need an available color.
