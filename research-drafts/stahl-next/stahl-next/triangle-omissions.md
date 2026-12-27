# A triangle of omissions with an extra name in one column

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $m+4$ points with $m\ge10$, give four points $1,2,3,4$
nonnegative integral weights $w_i$ of sum $W$. Choose three
ordinary points $H$. Require $1+e(S)$ names per five-set with
the following two changes.

* Omit **all six** sites consisting of $1,2$, one of $3,4$
  and a pair in $H$.
* On a site consisting of mark $4$ and four ordinary points
  meeting $H$ exactly once, require **one additional name**.

Disjoint sites must have disjoint palettes. Then at least
**$m-4+W$ names** are needed.

In particular, in a minimum-mass saving with seven positive
weights at $n\ge14$, **at most two unit marks center Hilton–Milner
classes**.

## The boundary comparison

Put $p=m-8$. Suppose $p+3+W$ names suffice. Use the
[four-mark palettes](four-signs.md#palettes), choosing just one
name on each ordinary site. Trim the marked palettes to the usual
demands, reserving the extra name on the indicated sites in
column four. Write $\widetilde V_4(X)$ for the column on a
four-set $X$ including any reserved name. The lists $K_3(I)$
and $K_4(I)$ are missing just for pairs $I$ of $H$. Call them
bad pairs. All $K_i$ with $i=1,2$ are intact.

Use the [two-omission proof](two-omissions.md#keeping-two-columns-at-a-time)
through [replacement at two pairs](two-omissions.md#replacement-at-two-pairs).
Those steps require columns one and two intact everywhere,
and all four intact at **one of each two disjoint pairs**.
Indeed the tie calculation needs the three disjointness
relations on just one side. Replacement uses repetition among
the four columns on that side and the occurrences in columns
one and two on both sides. These hypotheses hold since the bad
pairs intersect. The singleton bounds still follow from the
sites with all four marks, so the usual bounds on the number
of chosen ordinary names hold too.

Use the [final comparison orders](four-marks.md#comparison-orders)
and the [matrix of boundary errors](four-cores.md#two-kinds-of-boundary-at-size-two).
Its upper triangle has odd sum and each row has even sum.
The cut between $H$ and its complement has even sum. As in
[choosing a coefficient](two-omissions.md#choosing-a-coefficient),
take a nonzero $t_{ub}=t_{bu}$ with $u,b$ both in $H$ or both
outside. There is a nonbounding cell at a pair $E$ through $u$
opposite $b$, and a pair $J$ through $b$ avoiding $u$, with
$$
                 P(E)=P(J)=P(\{b\})=D,\qquad |D|=p+2 .
$$
This time $E,J$ are allowed to be bad.

### The first column

Consider [a triple opposite a pair](four-marks.md#a-triple-opposite-a-pair)
in the calculation for this cell. Use that proof's notation.
Thus $A$ contains $E$, $F$ contains $b$,
$P(A)=P(F)=D'=D-\{a\}$, and $X\supset A$ is a fixed
four-set opposite varying $Y,Y'\supset F$ with
$$
                     P(X)=P(Y)=P(Y')=C=D'-\{c\}.
$$
We have (2) of that comparison for $j=2$, and for $j=3$
whenever $F$ is intact. Even with the
reserved name, $\widetilde V_4(X)$ avoids $C$ and $c$, since
$c$ is in the union of the varying first columns.

We claim $c\notin V_1(X)$. Suppose it belongs. Then
$\widetilde V_4(Y)$ also avoids $C$ and $c$.

* If $u,b\in H$ then $Y$ meets $H$ at $b$. If that is its only
  point of $H$, choose an intact pair $I$ of $A$, possible
  since $b\notin A$. Then
  $K_4(I)$ contains both $D'\subseteq P(I)$ and the disjoint
  $\widetilde V_4(Y)$, requiring $p+1+w_4+2$ names where
  only $p+2+w_4$ fit. Thus $Y$ contains two points of $H$,
  and $X$ contains just $u$ of $H$. The same count at $F$
  using $\widetilde V_4(X)$ forces $F$ to be bad. Hence $J$
  is intact, since it contains $b$, avoids $u$ and differs
  from $F$ by its list size. Every pair of $A$ is intact too.
* If $u,b\notin H$, both $E,J$ are intact. Only $A-u$ can
  be bad among the pairs of $A$.

In particular $E$ is intact in all remaining cases. Each
$V_j(Y)$ for $j\ne1$ meets $D$ by $E$, avoids $C$ and avoids
$c$, so contains $a$. Thus all available $K_j$ on pairs of
$A$ contain $D$, using $P(A)=D'$ and the variation identity
for $K_1$.

If all these pairs are intact apply the
[triangle and further pair](four-marks.md#a-triangle-and-a-further-pair).
If $A-u$ is bad, prescribe the path $b,u,t$ for $J=\{b,t\}$
and the edge $A-u$, continuing from $t$ if it lies in that edge.
Any stable four-set meeting both intact pairs of $A$ contains
$u$ and hence misses $J$. In both constructions complete the
order with marks $1,2$ consecutive so that all omitted sites are
unstable. Every stable site with at most one mark has a name
in $D$, and two disjoint stable sites without one would need
$W+2$ names outside $D$. One extra name thus gives a coloring
of the stable sites with $p+3$ names, contradicting Schrijver.

### Two further columns suffice

We have proved (3) of the original comparison, $V_1(X)=L$.
The argument through (4) uses only column one. For (5) use
[the last comparison with two columns](two-columns.md#the-last-comparison).
Choose $j=2$ if $E$ is intact and $j=3$ otherwise. Then
$K_j(F)$ is intact since $E,F$ are disjoint. In the first
case of that comparison we have $V_1(X_0)=L$ and $V_j(X_0)=L_j$.
In its second case we know $a\in H(A)$. For $i\ne1$ with
$K_i(E)$ intact the column $V_i(Y_0)$ avoids $a$ and hence
contains $d$. Use $i=3$ if $E$ is intact and $i=2$ otherwise.
Since $i$ differs from both $1,j$, this excludes $d$ from
both required columns of $X_0$, giving the same equalities.
Thus $L\subseteq H(A)$ and $L_j\subseteq M_{1j}(A)$. The
disjointness $L_j\cap R=\varnothing$ from (2) gives (5) by
the size of $M_{1j}(A)$. The comparison orders now force every
$\gamma$ at a triple opposite a pair to point toward $E$.
[Removing the signs from two triples](four-marks.md#removing-the-signs-from-two-triples)
uses only $K_1$ and column two and fills the chosen cell.
This proves the theorem.

## Seven positive points

Suppose three distinct unit marks center Hilton–Milner classes.
Their six-point blocks agree by
[equal-weight exchange](thin-three.md#six-point-blocks-of-unit-centers).
Indeed every group would need at least two of the three centers,
since a block omits at most one positive point. Let $H$ be the
three centers, $1,2,3$ the other points in their block, and
$4$ the remaining positive point.

Erase the three classes and their units. The only possible
shortfalls are at the three omitted sites in the theorem.
Moreover any site consisting of $4$, one point of $H$ and
three originally ordinary points had the extra unit of demand,
and **none** of the three erased classes served it. Indeed for
the center it contains, say $h$, the site is disjoint from
the exception $B-h$ where $B=H\cup\{1,2,3\}$. For the other
centers the site is neither through the center nor the unique
exception. This gives the extra name in column four. The
remaining number of names is one short of the bound, a
contradiction.
