# Omitting two whole sites at an ordinary pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $m+4$ points, $m\ge10$, give four marked points $1,2,3,4$
arbitrary nonnegative integral weights of sum $W$. Choose any
pair $Q$ among the ordinary points. **Omit both sites**
$$
                         Q+1+2+3,\qquad Q+1+2+4 .
$$
On every remaining five-set require $1+e(S)$ names with
disjoint palettes on disjoint sites. The price is **$m-4+W$**.

The upper bound uses ordinary coloring and stars. Suppose for
a contradiction that $p+3+W$ names suffice, $p=m-8$.
In the [four-mark proof](four-marks.md#what-remains-to-fill)
we have all the usual information except $K_3(Q),K_4(Q)$.
All marked sites on ordinary triples and four-sets are intact.

## Keeping two columns at a time

The sign rules through [comparison of the first columns](four-signs.md#detecting-a-change)
and the [two-triple rules](four-signs.md#signs-at-two-triples)
use only $K_1$. In the [tie calculation](four-signs.md#a-triple-and-a-pair)
at two pairs $E,F$, the lists $L_2,R_2$ both avoid $S$ as usual.
At least one side has all three disjointness relations of (4),
since at most one of $E,F$ is $Q$.

As in [the two-column argument](two-columns.md#consistency-at-two-pairs)
this rules out a comparison using list $D$ and forces any
comparison with list $D-\{d\}$ to have $d$ just in the first
column on both sides. The first columns with $d$ removed are
constant by the formula there with $j=2$. If they differ we are
done. If they agree, write their common remainder as $T$.
Then for **every** $j\ne1$ the columns on the two sides are
$$
                    M_{1j}(A)\setminus T,\qquad
                    M_{1j}(B)\setminus T .
$$
Indeed the complementary pair rule puts the entries inside
the respective $M_{1j}$, each of which contains $T$. The
opposite first column forces avoidance of $T$, and $|T|=w_1$
gives equality. Thus the comparison is constant even without
the two missing lists. This gives the usual fillings through
common list size $p+1$.

## Replacement at two pairs

The [initial exclusions](four-palettes.md#where-the-extra-name-matters)
at common size $p+2$ still use only $K_1$ and the complementary
pair palettes. Consider the [replacement calculation](four-palettes.md#local-replacement-at-two-pairs)
with $P(E)=P(F)=D$ of size $p+2$. All extending four-sets
use $D$ in columns one and two. On at least one side they do
so in all four columns.

At an $\alpha$ comparison with common $p$-list $C$, some
name in $D\setminus C$ repeats on the side with all four
requirements. This forces the other name in both first and
second columns opposite, so it is excluded throughout the first
side. Thus on both sides the same name is forced throughout
at least columns one and two. With one side fixed, the other
side has its first column fixed by its size in $K_1$ outside
$D$ together with the forced name. This precludes an $\alpha$
change by the first-column rule. At an introduction with
sizes four and three, the one remaining name is again forced
in both columns.

Use **just occurrence in these two columns** when replacing
$\alpha$ by the real names. The enlarged lists still avoid
all one-mark palettes on the opposite trace. For the exclusion
at sizes four and two use column one and the complementary
three marks. For two triples use the split $13,24$. In both
cases each of the chosen marked sites misses at least one
of the first two marks, so the additions avoid its palette
as required. These are all the size-six exclusions needed.
At sizes seven and eight a name added from a fixed four-set
is absent opposite, even after additions, by occurrence in
two columns. Thus the same [comparison of boundaries](four-palettes.md#comparing-the-boundaries)
applies. For the distinguished list at [a pair and a singleton](four-palettes.md#the-pair-opposite-a-singleton)
use column two whenever a further column meeting $D$ is needed.
This proves the usual bounds on $|O|$.

## Choosing a coefficient

Use the [final orders](four-marks.md#comparison-orders) and
the [symmetric matrix](four-cores.md#two-kinds-of-boundary-at-size-two)
$t$ of boundary errors. Its row sums vanish and its upper
triangle has odd sum. There must be a nonzero $t_{ub}=t_{bu}$
with **both endpoints in $Q$ or both outside $Q$**. Indeed
the edges crossing the cut have even total by summing the
two rows at $Q$.

Choose a nonbounding cell with pair $E$ containing $u$
opposite singleton $b$, and a further pair $J$ through $b$
avoiding $u$ from the other nonzero sum. They have the common
list $D$ of size $p+2$ as in (1) of
[four-marks.md](four-marks.md#what-remains-to-fill). Neither
$E$ nor $J$ equals $Q$. We verify the comparison there for
this choice.

## A triangle missing one edge

In [the triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
all of (2) holds for $j=2$, and all four columns of $Y$
meet $D$ by $E$. If $V_1(X)$ contains $c$, the same reasoning
would give a triple $A$ containing $E$ and avoiding $b$
such that all available $K_i$ on pairs of $A$ contain $D$.
In fact the inference for $K_j(I)$ uses $Y$ avoiding $I$
and $P(I)\supseteq D'$, whenever this $K_j(I)$ exists.

If $Q$ is not a pair in $A$, use the
[triangle and further pair](four-marks.md#a-triangle-and-a-further-pair).
Otherwise $u,b$ both lie outside $Q$ since $b\notin A$.
Thus $A=Q+u$. Write $J=\{b,t\}$ and prescribe
$$
                        b,u,t\qquad\text{and the edge }Q .
$$
If $t\in Q$ continue the path from $t$ to the other point of
$Q$, otherwise use the disjoint edge. A stable four-set meeting
both intact edges of $A$ must contain $u$, since the other
endpoints form $Q$. It then misses $J$.

In either construction all stable sites with at most one mark
meet $D$ in their palettes. The two omitted sites can themselves
be made unstable by putting marks $1,2$ consecutively when
completing the path or paths. Two remaining disjoint stable
sites avoiding $D$ would require $W+2$ names on complementary
pairs of marks where only $W+1$ are available. This gives the
same contradiction to Schrijver, proving (3).

The comparison through (4) uses column one. For (5), $E\ne Q$
ensures all $R_j$ have the usual sizes, so the second source of
$\alpha$ forces $d$ throughout the last three columns of $Y_0$
as before. Only $V_1(X_0)=L,V_2(X_0)=L_2$ are needed, and
both follow regardless of $F$, by the intact columns. Thus (5)
follows by [column one and the pair $12$](two-columns.md#the-last-comparison).
The [remaining change of chains](four-marks.md#removing-the-signs-from-two-triples)
uses only $K_1$ and column two. This fills the chosen cell,
the required contradiction.

## Two marked leaves

In a saving on $n\ge14$ with five marked points take any
unit center $x$. No color can have all its exceptions through
a four-set consisting of two other marks and an ordinary pair.
Indeed [ordered repair](repair.md#exceptions-through-a-common-trace)
and deletion of this color and the unit leave losses only
at extensions by the last two marks. Even discarding those
sites entirely leaves the price one above the remaining
palette by the theorem.
