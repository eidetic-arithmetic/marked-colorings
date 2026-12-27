# The direction of shortages at an exactly matched pair

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Matched exteriors](Matched-Exterior.md) ·
[Static matches](Static-Exterior.md)

## Result

Take $q+r=n$ in the [actual marked setting](Opposite-Slices.md#two-distances).
Use a shortest four-unit interval with full lists,
oriented as in [matched exteriors](Matched-Exterior.md#result),
and the same band $r\le |x\cap J|\le q-r$. Suppose
$xK,-xK$ are clean with the same pair $H$.
If $H\ne PQ$, **all exterior row lists are full and
some exterior column list is short**.

Here rows refer to points of $K$ and columns to those
of $V$. The fact that there must be a shortage is
[already proved](Matched-Exterior.md#full-exterior-lists).
Assume for contradiction that there is a short row.

## A name kept throughout the exterior first steps

Let $U$ be the union of all internal lists. The exterior
interval $xK,xV$ is a shortest three-unit interval,
and its first and reverse steps can be read as first
steps at $xK,-xK$. The two starting offsets are one.
Every exterior column is full. Thus all gains are the
same disjoint column lists of size $s$ on the two sides.
The loss lists have size $s+1$.

Write $H=ab$, $a\in LP,b\in RQ$. At least one of the
two mates of $a,b$ lies on a common gain list. By
[the two-set test](Matched-Exterior.md#the-state-and-its-exterior-changes)
its partner in the corresponding residual difference
cannot be lost in **any** row on either side. Hence
one name $h\in H$ is never lost.

There are at least three short rows. Indeed if there
are $d$ short rows, the common loss lists use $sr-d$
of the $sr+2$ available present names. At a short row
the two loss lists need two further names each, all
four different, outside the common lists. The name
$h$ is also outside these lists and unavailable. Thus
$d+2\ge5$.

Call $T=K-u+v$ active if $u$ is a short row. For each
such $T$, the two exterior changes have the form
$$
                C\sqcup A,\qquad C\sqcup B,\qquad
                |C|=2s-1,\qquad |A|=|B|=2,
$$
where $A,B$ are disjoint exclusive losses. None of these
changes uses $U$. Thus $xT,-xT$ differ on exactly
$U\sqcup A\sqcup B$. By [alternating shortages](Alternating-Shortages.md#result)
they form a shortest four-unit interval with full lists,
both offsets zero.

## The two comparisons at a neighbor

Choose $y=x-i+j$ with $i,j$ in the same internal pool,
so the neighbors are still in the band. For every active
$T$ both steps from $xT,-xT$ to $yT,-yT$ are full and
confined to $U\sqcup A\sqcup B$. Both new offsets are
one. In particular **both new vertices retain $h$**.
A residual name absent from $H$ has the same value on
both new vertices, since the exterior gains at the match
are common. This value is zero outside at most one
exterior column for each such name.

Write $f=E(yK,-yK)\ge0$. The exterior interval $yK,yV$
has excess $3-f$. If $f=0$, both $yK,-yK$ have offset
zero by the full first exterior steps to $yT,-yT$.
For any active cell let $F$ be the changes on the
exterior step at $yK$, and use $G$ for those at $-yK$
on another active cell off its row and column. Write
$e_F,e_G$ for the two step excesses. Let $M$ be the
names differing at $yK,-yK$, hence constant between
$yK,yV$. The bounds at remaining distances $r-1,r-2$
give
$$
 \begin{aligned}
      3-f-e_F+2|F\cap M|&\le2,\\
      3-f-e_F-e_G+
          2\big(|F\cap G|+|(F\triangle G)\cap M|\big)&\le2 .
 \end{aligned}                                                   \tag{1}
$$
The first applies to either side. The second comes by
complementing the step at $-yK$ to a reverse step at
$yV$. When $f\le1$ neither step changes any member
of $M$. When $f=2$, if one step changes a member of
$M$, it is full. If the other step does not change
that member, it too must be full and avoid $M$.

One further observation concerns a cell on a side
where $yK$ is clean with a singleton obtained by
dropping $k\in H$. Suppose the exterior step there
is full and avoids $U$. Then **it gains $k$**. Indeed
the full step $xT\to yT$ changes the natural internal
lists of $i,j$, plus one gain $\lambda$ outside $U$.
The only available gains there belong to $A$ since
$B$ is present at $xT$. Thus
$$
                     F=((C\sqcup A)-\lambda)\triangle\{k\}.
$$
Its size $2s+1$ forces the assertion. The same applies
with sides exchanged.

## Neighbors introducing no new residual name

We first show it is impossible if both readings at
$yK,-yK$ are contained in $H$. By the
[one-error and leaf rules in the band](Static-Exterior.md#result)
and $H\ne PQ$, a step with this property leads to one
of the following.

* The unchanged clean reading $H$ or one of its
  singletons cleanly.
* The empty reading or a singleton in $H$, with
  a surplus on the departure.

Indeed any error requires a changed reading and
therefore must mark the step. An erroneous reading
contained in $H$ can only be an empty reading or a
path-zero leaf. For two such marks the erroneous
names differ since the departures differ.

The excess $f$ is just the Hamming distance of the
two readings minus the number of marks. Thus $f\le2$.
If $f\le1$, both vertices must agree on $h$ by (1)
and its presence at $yT,-yT$. If both omit it,
both exterior steps gain it at **every** active cell.
This is impossible for $f=0$ by (1) on two cells off
each other's row and column. The case $f=1$ with
both omitting $h$ would require two clean readings
differing by one within a singleton, impossible.

Hence for $f\le1$ both retain $h$. The unchanged
clean reading has offset one, as does the marked
singleton. Since $f=0$ requires offset zero at both
ends, this leaves only

* two clean readings of $h$ for $f=0$,
* one clean reading of $h$ and one unchanged clean
  reading for $f=1$.

Indeed a marked singleton costs one in $f$ and the
readings differ by at most one. In the first case
the preceding observation forces both sides to gain
the other name of $H$, contradicting (1) off the
row and column. In the second case the exterior step
from the singleton has odd excess by the offsets,
so is full by (1). It cannot change the missing name,
since that name belongs to $M$, again a contradiction.

If $f=2$, both readings are different clean singletons.
The side omitting $h$ must gain it at every active
cell, and the other never changes it. Thus on the
other side every active step is full and avoids $M$
by (1), using the existence of another active cell
off both indices. This includes avoidance of $U$.
The observation forces gaining the missing name on
that side too, again impossible since it belongs to
$M$. This proves the exclusion.

## The extra reading at $PR$

The preceding exclusion handles $H=LR$. By interchanging
the original endpoint roles it remains to consider $PR$.
Use $i,j\in I$. A reading not contained in $PR$ can
only be **$PQ$ with a list omission on the arrival**.
Indeed a clean neighbor can only stay at the pair or
drop a name. With a mark the reading differs by at most
two bits. This leaves $PQ$ and $RPQ$ among additional
readings. The triple omission requires an arrival in $J$
by [orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).
A surplus at $PQ$ would require gaining all $s$
arriving names as well as $Q$, above capacity.

Take this $PQ$ on the first side. The other side
cannot have $PQ$ as well, since omissions on the two
different arrivals would give $f<0$. Thus $Q$ differs
at $yK,-yK$ but not at $yT,-yT$, forcing $f\ge2$
by (1). The only possibilities on the other side are

* clean $R$, with $f=2$,
* $R$ with a surplus of the very name omitted on the
  first side, with $f=3$,
* the empty reading with that same surplus, with $f=2$.

This list follows by subtracting one per erroneous
name from the reading distance, with no subtraction
for a common error. In each case $e_F+e_G\le 4-f$.
For $f=3$ the second side starts at offset one and
ends at one, so its excess is even and at most zero.

Use active cells outside the possible gain column
of $Q$, so the first side loses $Q$ and the second
does not change it. If $h=P$, the second side must
gain $P$ and the first retains it. For two cells off
their row and column the parenthesis in (1) is then
at least two, impossible. Such cells exist since
$r\ge3$ and at least three rows are short.

If $h=R$ and the second reading is $R$, the first side
changes both $R,Q$ in $M$, contradicting the first
bound of (1), even for $f=3$. If $h=R$ and the second
reading is empty, both sides gain $R$. This common
change together with the change of $Q$ again gives
at least two in the parenthesis of (1). This completes
the proof.
