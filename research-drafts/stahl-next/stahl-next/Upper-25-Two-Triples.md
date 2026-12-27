# Two ordinary triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use two distinct unit marks $x,y$ on $15\le l\le18$ points.
Prescribe two ordinary triples $R,S$ and two four-sets, with
all four ordinary parts pairwise disjoint. Give each five-set
demand one plus its weight minus the number of rows it contains.
Require disjoint palettes at disjoint sites. Assume either of
the following.

1. One four-set meets just one mark. Alternatively, at $l=15$,
   one meets both marks and the other is ordinary.
2. Both four-sets are ordinary. For one of them, $T$, require
   at least one name on $T+u$ at every ordinary point $u$
   outside the four rows.

Then at least **$l-6$ names** are needed.

## The order lemma

The following small transversal fact will be useful. Take
two lists $F,G$ of three triples each on the same ground set.
For each list specify at most six forbidden subsets of size
three, allowing at most one of the twelve subsets to have
size two instead. There are disjoint sets $E,L$, of size at
most three each, hitting $F,G$ respectively, neither containing
a subset forbidden for its own list.

Interchange lists if necessary so any forbidden pair applies to
$E$. Call a point repeated in a list if it belongs to two or
more of its triples.

* If $p$ is repeated in $F$ and $q$ in $G$ with $p\ne q$,
  start $E,L$ with $p,q$. If $E$ needs to hit one more
  triple, avoid $q$ and the forbidden pair in choosing a point.
  If $L$ needs another point, choose it outside $E$.
* Suppose both lists have repetitions but the only repeated
  point in either is the same $p$. Outside $p$ the three
  sets in each list are pairwise disjoint, with sizes
  $2,2,2$ or $2,2,3$. If all three in $G$ contain $p$,
  take $L=\{p\}$. There are 8 or 12 ways to take one point
  from each residual set of $F$. A forbidden pair destroys
  at most 2 or 3 ways respectively and leaves at most five
  forbidden triples, so this suffices.
  Otherwise $G$ has 12 such choices, and start $E$ with $p$.
  If it needs a further point, at least two distinct choices
  avoid the forbidden pair. At most three of the 12 choices
  for $L$ contain both these points, so at least nine are
  disjoint from some admissible $E$. At most six are forbidden.
* If only one list has repetitions, hit that list by at most
  two points avoiding a forbidden pair. There are at least
  nine ways to hit the three disjoint triples of the other
  list avoiding those points. At most eight are forbidden
  since a pair can destroy at most three ways.
* Finally suppose each list consists of disjoint triples.
  Consider the 27 ways to take one point per triple in $F$.
  Discard at most eight forbidden choices and at most three
  equal to a triple in $G$. For any remaining $E$ there are
  at least six transversals of $G$ disjoint from $E$,
  taking one point per triple. If they are all forbidden,
  there are exactly six. Then $E$ meets the triples of $G$
  in sizes $2,1,0$ in some order. In particular $E$ is
  exactly the part of their union missing from the six
  forbidden triples. At most one $E$ fails this way.

## Construction through size five

Suppose there are $b=l-7$ names. In case 1 use the indicated
mixed row as extra row with ordinary part $Q$ and protect
the other three rows. In case 2 protect all four, using
[the reduced permissions for the row $T$](Upper-25-Four-Protected.md#removing-signs-at-the-unused-points)
and the corresponding additional allowed sites. Use
[the signed chains](Upper-25-Two-Marks.md#the-permitted-signs)
on the $m=l-2$ ordinary points, with dimension $d=b+5-s$
at size $s$.

The only blocked ordinary six-set is $R\cup S$. Every seven-set
has an allowed site since at most two rows fit. As in the
[pair proof](Upper-25-Short-Row.md#large-faces-and-row-permissions),
label the blocked six-set by $R$ and permit $+R$ also for
$A\subseteq R\cup S$ and $B$ avoiding that union, and
symmetrically. A new permission requires $A$ to contain $S$,
so there is a row cone to $S$ unless $A=R\cup S$, when $R$
has only one sign.

Through size five use the
[large faces](Upper-25-Two-Marks.md#the-large-faces)
and [positive-facet convention](Upper-25-Two-Marks.md#a-positive-facet).
In that calculation seven points outside $Q$ suffice and
are available before the last one or two additions. There
are no double signs without a row cone at those sizes.
At size five, among available row cones, **prefer one pointing
to the smaller side**. In particular when the negative side
is nonempty and cannot enlarge to become $Q$ of size two,
no term at size five or six contains the $b$ positive names.
Use also the reversed statement.

## Projecting the two row signs

At size four the new case without a row cone has both signs
on $R,S$. Thus $A,B$ are pairs outside the triples and
neither four-set has a protected sign. The extended permission
through $R\cup S$ is absent here and on all enlargements.
Neither pair equals $Q$. This is automatic except when
$l=15$ and the extra row contains both marks. In that case
if $A=Q$, $B$ would have to avoid the ordinary four-set as
well, or that row would have its negative sign. Only one
point is available for $B$ outside all four ordinary parts.

As in the
[fourteen-point calculation](Upper-25-Fourteen-Pair-Triple.md#the-two-double-signs),
for every point $i$ outside $A\cup B$ choose three names
$W_A(i)$ on $A+i+x+y$, or two if the extra row occurs.
Define $W_B(i)$ similarly. Neither triple can occur there.
The absence of protected four-set signs rules out all
protected four-sets on these mixed sites. Again at most one
list has size two, necessarily at a point outside $R,S$
by disjointness from $Q$.

Let $Z$ be the incoming $b$-cycle. Consider a ridge on $+R,-S$
and $b-1$ ordinary names occurring in $Z$. Each contribution
comes through a size-five cone on one of the two row signs,
the other sign coming from a size-six term.

* A positive first addition cannot give the cone to $+R$.
  That would require the new point in $R$, making $-S$
  available toward the smaller side. Thus it gives a cone
  to $-S$. Two successive positive additions could leave
  $+R$ available only with both points in $R$. Both orders
  then use the cone to $-S$ and cancel.
* Likewise a negative first addition must give the cone to
  $+R$, and two successive negative additions cancel.

Thus there are additions $+i,-j$. The negative names in
the ridge avoid $W_A(i)$ and the positive names avoid
$W_B(j)$. If the size-six term uses $+R$, then $i\in R$
and $j\notin R$. If it uses $-S$, then $j\in S$ and
$i\notin S$.

Apply the order lemma to
$$
         F=(W_A(i):i\in R),\qquad G=(W_B(j):j\in S).
$$
Forbid $W_B(k)$ in $E$ and $W_A(k)$ in $L$ for the
$m-10\le6$ points $k$ outside $A,B,R,S$. Put $E$ first,
$L$ last. In every possible contribution
$$
                   \min W_A(i)<\max W_B(j).
$$
For the $+R$ alternative the left side is in $E$.
If $j\in S$ then $W_B(j)$ hits $L$, disjoint from $E$.
Otherwise $j$ lies outside $A,B,R,S$, so $W_B(j)$ was
forbidden in $E$. Either way the right side is later.
For the $-S$ alternative the right side is in $L$. Now
$i\in R$ gives a hit in $E$, and otherwise $W_A(i)$ was
forbidden in $L$.

## The final fillings

A ridge as above with $b-1$ positive names is impossible since
$|W_B(j)|\ge2$. Thus $Z$ fills on the permitted symbols. In
fact the only possible obstruction without a single-sign
ordinary cone would be the full sphere on $b-1$ ordinary
symbols and the two triples.

Use the [facet comparison](Upper-25-Fourteen-Pair-Triple.md#filling-and-completion).
In the filling, coefficients on facets with all $b$ ordinary
names positive are independent of row signs by the size-five
omission. The same holds for negative names. Keeping row signs
$+R,-S$ and flipping ordinary signs in the chosen order crosses
no ridge of $Z$, by the strict inequality. The two coefficients
therefore agree. If both are one all signs are permitted, so
add the full sphere. Thus both types of facets can be omitted.

Complete the construction as in the same comparison. At size
four with just one double row, size three with two, or size
two with three, orient to have nonempty negative side unable
to reach $Q$ of size two. This is possible by the same choices
as for a pair and a triple. At size two on one side there is
always a row cone from an unmodified four-set. With opposite
singletons four double signs are impossible, in case 2 by
the reduced permissions on $T$. In each potential obstruction
the facet using all $b$ positive names is now absent, so use
zero. At a singleton in case 2 a row cone is available even
outside the rows, and in case 1 the dimension suffices.
This constructs the impossible chains on fewer than $m$
symbols.
