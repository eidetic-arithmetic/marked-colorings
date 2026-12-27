# A single intact column over a four-set

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $Q$ be an ordinary four-set on $m+4$ points, $m\ge10$,
with four marks of arbitrary nonnegative integral weights $w_i$
of sum $W$. Require disjoint palettes at disjoint sites.
At $Q+2,Q+3,Q+4$ require only **one common name $h$**, used
also at an ordinary extension $Q+x$. At all other five-sets,
including $Q+1$, require $1+e(S)$ names.

The price is at least **$m-4+W$**. Thus even losing the entire
weight contribution at each of these three sites cannot save a
name. We use the [two-column argument](two-columns.md#theorem)
with a change in how to break ties. Any possible extra boundary
errors have the same singleton $x$.

## A tie pointing toward the pair

Use the [four-mark notation](four-marks.md#what-remains-to-fill)
and suppose $p+3+W$ names suffice, $p=m-8$. Retain $h$ on the
four specified sites. Use column one first, and in column two
put $h$ first, preferring its presence. All the pair and triple
palettes are unchanged in size. A four-set missing $Q$ avoids
$h$ in every column.

The [change of sign](four-signs.md#detecting-a-change) still
forces (2) there, namely the identity of every $K_1$ on the
fixed four-set with the common ordinary list together with both
varying first columns. Indeed if those columns agree and the
comparisons differ, they must equal the fixed first column.
If one varying side is $Q$, its second column is then contained
in the other varying second column by the two-column bound.
Both have $h$, absent opposite, so the signs are the same.
Otherwise use the original size argument. We retain the avoidance
in (3) for every further column on the fixed side. In particular

* **if $Q$ is fixed with opposite variation then $h$ is absent
  from the common $K_1$ on all six pairs of $Q$.**

Indeed $h$ is in the second column of $Q$ and absent from
$P(Q)$. The [tuple comparisons](two-columns.md#small-lists)
at two triples apply as before. When comparing constant $K_1$
lists their inequality needs a full further column at one fixed
four-set. The fixed four-sets on the two sides cannot both
equal $Q$, so use the one different from $Q$.

Keep the [rule at a triple and a pair](four-signs.md#a-triple-and-a-pair)
with just this exception. If the compared $K_1$ lists tie,
the pair $F$ misses $Q$, and $h\notin K_1(F)$, point
**toward the pair**. All other ties still point toward the triple.

### Consistency

At two disjoint pairs $E,F$ with the same ordinary list $D$
of size $p+1$, only the case of equal $K_1$ lists needs checking.
There are no contributions from the rule on two triples.
If the exception applies to $F$, then $x\in F$, since $h$
is absent from $P(F)$ and occurs on $Q+x$. The other pair
must meet $Q$, since its $K_1$ also lacks $h$. Thus every
contribution points toward $F$, whether the triple extends $E$
or $F$.

Suppose neither exception applies and there are contributions
both ways. The two fixed four-sets with opposite variation both
differ from $Q$. Otherwise the opposite pair misses $Q$ and its
$K_1$ lacks $h$, by the tie and the observation above.
Thus in the [original calculation](four-signs.md#a-triple-and-a-pair)
all $L_j,R_j$ for $j\ne1$ are disjoint from $S$.

No $\alpha$ used in that calculation can involve $Q$. Otherwise
the opposite pair misses $Q$, so its $K_1$ must contain $h$
or we would have used the exception. Thus $h$ belongs to $S$
or $D$. The first is impossible since $Q$ uses $h$ in column
two, which lies in the corresponding second list together with
at most one member of $D$. In the second case $h\notin P(Q)$
forces the comparing list to be $D-\{h\}$ with two four-sets.
The normal opposite side would have to use $h$ in column one
or in all three other columns, by the disjointness from $S$
and the complementary pair rule. It avoids $h$ throughout.
This proves the exclusion, so the original consistency proof
applies to all remaining comparisons.

## The only exceptional singleton

The [large-list argument](two-columns.md#large-lists) applies.
Every column opposite a pair with maximum list $D$ meets $D$,
including the short columns by the ordinary site $Q+x$.
At the replacement on two pairs, if $Q$ is among the varying
four-sets, the fixed side forces $h$ in all columns of each
alternative, the first column is fixed and $h$ in column two
breaks ties. At a pair opposite a singleton with common list
$D$ of size $p+2$, the proof using a distinguished list $D$
works when $h\in D$. A reversed tie cannot occur since $K_1$
of the given pair contains $D$. This is enough to exclude
$|O|\le p+2$ by taking $D$ to contain all ordinary names.
The upper bounds are unchanged.

Use the [final comparison orders](four-marks.md#comparison-orders)
and consider (1) of that proof, a pair $E$ opposite a singleton
$b$ with a further pair $J$ through $b$. We need only the case
**$b\ne x$**. Indeed for a nonzero symmetric coefficient
$t_{ib}=t_{bi}$ in the [boundary calculation](four-cores.md#two-kinds-of-boundary-at-size-two)
we can choose the order with $b\ne x$. There would be a
nonbounding cell of this form, with $i\in E$, and another
giving the required pair $J$.

In the [last comparison](four-marks.md#a-triple-opposite-a-pair),
the pair $F$ contains $b$. If it misses $Q$ then $b$ lies
outside $Q+x$, whence $h\in P(\{b\})=D\subset K_1(E)$.
Thus no tie can reverse here. Moreover the fixed four-set
$X$ on the side of $E$ cannot be $Q$. That would force $F$
to miss $Q$ and $K_1(E)$ to lack $h$. Hence (2) holds in
every column. As in [the two-column proof](two-columns.md#the-last-comparison)
make $Q$ unstable on the cycle and use a normal one of $Y,Y'$
for the triangle argument.

In the proof of (5) there, if $Y_0=Q$, again $h\in D$ since
$E$ misses $Q$. The avoidance of $a$ in columns $j\ne1$ forces
$h=d$ and $X_0$ avoids $d$ throughout. For normal $Y_0$ the
same avoidance at $X_0$ follows as usual. Thus in both sources
of $\alpha$ toward $A$, the columns of $X_0$ lie in $L_i$.
Now $X_0=Q$ would imply $F$ misses $Q$, so $h\in D$.
It cannot lie in $D'$ and hence is $a$. But $a\in R$ and
$L_2\cap R=\varnothing$, contradicting $h\in V_2(Q)$.
All the columns used in (5) are therefore full.

This completes the comparison. The [removal at two triples](four-marks.md#removing-the-signs-from-two-triples)
needs only a further column meeting $D$ opposite $E$, which
we have even at $Q$. This fills all required cells and proves
the theorem.
