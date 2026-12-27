# Erasing a center without restoring all its exceptions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Suppose a first failure of the rank-five residue-four formula
has $z\ge5$ marks and **at least 22 ordinary points**. Retain five
of the marks $T$. Write $W$ for their total weight. It is
impossible to erase the other marks and the same number of
weight units in colors, with the following properties.

* The remaining colors are intersecting and meet demand
  $1+e_T(S)$ except possibly at sites with exactly four marks
  of $T$.
* At sites with at most two marks of $T$, each membership in a
  remaining color was already present in that color originally.

Here one erases **one color per unit of erased weight**. Arbitrary
losses with exactly four of the five retained marks are allowed.
No minimality in the new weights is assumed.

In particular, taking maximal classes on $n\ge28$ points with
six marks, a unit $y$
cannot center an $M_{43}$, a star of four transversal pairs with
three marked leaves and one ordinary leaf. There are also
restrictions on classes with just three marked leaves and no
ordinary leaf, particularly when a pure exception is split.

## Ordering only original ordinary points

Put $m=n-5$, $p=m-8$. After the erasure we have $m-4+W$
names. Trim to demand on all required sites. Use the
[five-mark theorem](five-squares.md#which-sites-are-needed),
which requires the site $T$ and sites with at least two points
off $T$, including the ordinary coloring. It gives the
[two four-sets](rainbow-exceptions.md#the-two-four-sets)
$X,B$ in the new ordinary ground. Set $R$ equal to its other
$p$ points. A set of $W+4$ names $P$ accounts for the palette
on $T$ and the three other names seen on **both** sides inside
$T\cup X,T\cup B$. The remaining names are $c_v$ for $v\in R$,
each serving $X+v,B+v$.

Let $R_0$ consist only of the originally ordinary points of
$R$. Thus $|R_0|\ge22-8=14$. All $X+v,B+v$ memberships just
specified are original. For each nonempty $D\subseteq R_0$,
some original class $c_v$, $v\in D$, has a member avoiding $D$.
Otherwise delete those points and classes in the **original**
saving. The order decreases by $|D|$, all weights survive and
at least thirteen points remain. This contradicts first failure.

As in [the ordering argument](rainbow-exceptions.md#a-general-ordering-argument),
take the points of $R_0$ in succession, choosing $v$ with an
original member $E_v$ avoiding all still unchosen points.
Each $E_v$ meets both $X$ and $B$. Give $v$ the points of
$E_v\cap(R_0\cup T)$ as predecessors, at most three, all marks
or earlier points. No order or witnesses are needed for
$R\setminus R_0$.

On a site in $T\cup R_0$ with at most two marks, any name $c_v$
requires $v$ and a predecessor. Indeed the site was an original
member, must meet $X+v$ and must meet $E_v$. In particular
$v\in R_0$. So independent sites of this kind use only $P$.
On an ordinary site in $R_0$ even $P$ is unavailable, by its
occurrences on the two sides. Also each $X+i,B+i$ with $i\in T$
uses only $P$, by comparison with $B+v,X+v$ respectively.

These are precisely the conditions for the
[four-group argument](rainbow-greedy.md#two-fours-and-a-triple).
Its forbidden configurations use ordinary five-sets, three
ordinary fours with one mark each, or two such fours and an
ordinary triple with two marks. The
[graph lemma](rainbow-greedy.md#a-graph-lemma) on the first
fourteen points of $R_0$ gives the contradiction.

## A class at the sixth mark

Let $y$ be the sixth mark, of weight one. Call a member of
a class $F$ missing $y$ an exception. Suppose every exception
has exactly four points of $T$ apart from some exceptions
of the form $Q+v$, with $Q$ a fixed four-set consisting of three
points of $T$ and one originally ordinary point, and $v$ ordinary.
Then erase $y$ and $F$. We need to restore only the latter list.

Use [ordered repair](repair.md#ordered-repair) with the other
colors at $Q+y$. Every one of their members missing $y$ meets
$Q$. A tight exception $Q+v$ needs one fewer name than $Q+y$,
and $F$ serves the exception. Thus the remaining names at $Q+y$
cannot all be present there, even if $F$ missed $Q+y$. Every
exception needing restoration can be transferred. All drops
are paid by the reduction at $y$. Every addition has three
points of $T$, as required above. The argument includes an
empty list or a single three-mark exception.

In particular the $M_{43}$ is impossible, since every exception
contains its four leaves. More generally the same exclusion
holds for **any** positive weight $w$ at $y$ if there are $w$
distinct such classes there. Erase them all. For each class
carry out one round with its own $Q$, transferring one payment
at each still deficient site of its list. At every such $Q+y$
the remaining names number at least $1+e_T(Q)$, since only $w$
names were erased. Earlier rounds cannot drop any of these
memberships, since the marked triples of any two rounds meet.
At a deficient site at least one name from this supply is
absent. Process the names in order, giving each all still
untransferred sites of this round needing payment where it is
absent. Earlier additions also meet the whole list. A drop at
a site through $y$ costs at most one per round and is outside
that round's original erased class. Thus the $w$ units pay
for the erased through-center memberships and all drops.

## A split exception

Suppose the six marks all have weight one. Write $B_0$ for
their support. Let $E_i=B_0-i$ be a pure exception split between
two ordinary centers $x,x'$. Suppose a class $M_{33}$ has center
$y\ne i$ and its marked leaves are $J$. Then it has **at least
four exceptions**.

Indeed the class serves $E_i$ and by [exchange at a split](thirty.md#six-unit-marks)
it serves $E_i-y+x,E_i-y+x'$. Its three leaves must belong to
$E_i-y$. Both exceptions have exactly four retained marks,
where $T=B_0-y$. There must be another exception missing the
fourth point of $E_i-y$, since the whole common trace of the
exceptions consists of the leaves. If there are only three exceptions in total, the
third cannot be $T$, which contains that
fourth point. It has either four or three retained marks.
This gives the forbidden erasure in the preceding section.

At $n=29$ a three-leaf star of this kind has at most **8,334**
members. At or below triangle size it has at most 8,125.
Above triangle size the center is the maximum-degree point.
Indeed at any other point at least $\binom{26}3$ extensions
of a transversal pair miss it, exceeding the
[diversity allowance](heavy.md#two-four-sets-suffice-above-triangle-size).
Apply the [tail graph count](link.md#keeping-the-number-of-exceptions-in-the-price-table)
with three common points and at least four exceptions.
The largest unforced allowance is 509, added to 7,825 forced
members. For the numerical maximum take the rows
$(g,3,\cdot)$ with $g\ge4$ in `types(29, caps(29))` from
[the integer table](link.py).
