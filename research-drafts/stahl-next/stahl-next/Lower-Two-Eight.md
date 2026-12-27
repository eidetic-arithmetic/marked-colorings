# Two larger cores cannot use just eight positive points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Consider a deficient four-set $X$ in a cover on sixteen points by
$7+W$ intersecting five-families with demand $1+e(S)$ and arbitrary
nonnegative integer weights. Use
[the singleton notation](Lower-Single-Empty.md#theorem) and
let $P=\{y\in Y:a_y>0\}$. If $m=2$ then **$|P|\ge9$**.

By the [surplus theorem](Lower-Surplus.md#theorem), $z\ge2$.
The [two-core counts](Lower-Negative.md#setup) give $z\le3$ and
show that a negative entry would already force $|P|\ge9$.
Thus assume all entries nonnegative. Trim the two larger cores
by keeping at each point exactly $a_y$ of its occurrences. The
rows so obtained have sizes at most five, with total $7+z$. In
particular each has size at least four. As in
[the three-row argument](Lower-Active.md#assigning-just-the-necessary-incidences),
a site on $Y$ missing a point of each row cannot use either
larger core color.

Each point of $P$ is in at most two rows, and at most $z-1$
points can be common to the two rows. Indeed the
[submodular bound](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
on any $z$ common points would give $2z\le2z-1$, as neither
original core fits. Thus $|P|\ge8$.

Suppose equality holds, so there are $z-1$ double entries.
Partition $P$ into two four-sets $A,B$, each contained in its
own row. This is possible since each row has size at least four
and together they cover $P$. Put $Z=Y\setminus P$. For a set
$S$ write $S_P=S\cap P$, and similarly for $X$. Call a subset of
$P$ mixed if it meets both blocks.

## The colors on smaller traces

Use the following partition of the original families.

* $\mathcal K$ consists of the two giving the larger cores and
  the $e(X)$ missing from the restriction to $Y$.
* At each $v\in Z$ put aside the $1+e_v$ singleton families
  centered there. Call these the labels at $v$.
* $\mathcal B$ consists of all remaining families, so
  $|\mathcal B|=1+e(P)$. These are the $z$ empty-core families
  and the singleton families centered in $P$.

For **any** site $S$ with $D=S_P$ mixed of size two or three,
at most $e(D)$ families of $\mathcal B$ can serve $S$. If $D$
is a triple the disjoint site $P\setminus D$ must use $1+e(P
\setminus D)$ families of $\mathcal B$, which proves the claim.

For $|D|=2$ let $C=P\setminus D$ and
$\mu=\sum_{y\in D}(a_y-1)\le2$. The singleton families centered
in $D$ number $e(D)-\mu$. If the claim fails, choose $1+\mu$
families of $\mathcal B$ serving $S$ which are not among those
singletons. At least four points of $C$ have entry one, so choose
one such $y$ at which no chosen singleton is centered. At $C-y$
the $1+\mu$ chosen families are unavailable by disjointness, as
are the $e(D)-\mu$ singleton families centered in $D$ and the
$e_y$ centered at $y$. No larger core fits there. The resulting
upper bound $e(C-y)$ falls short of demand, a contradiction.

## On the four pairs

For a mixed triple $D$ and distinct $v,w\in Z$, at most one
label at $v,w$ can be absent from $D+v+w$. Indeed the bound just
proved allows at most $e(D)$ families of $\mathcal B$, and neither
larger core fits. A member of a label missing its center is called
an exception.

Pair $A,B,X$ internally, with the pairing in $P$ to be decided
below. For a full choice $p$ from the four pairs in $P$, write
$q=P\setminus p$. For distinct $v,w\in Z$ consider
$$
                         p+v,\qquad q+w .
$$
Neither site contains a whole row. At the first site the labels
can supply $1+e_v$ colors and at the second $1+e_w$. Thus
$\mathcal B$ must supply at least $e(p),e(q)$ respectively, and
the disjoint pair has only **one** spare color in total.

Among all five-sets contained in $p\cup X$, at most one distinct
label occurs. Indeed take a mixed triple in $q$ and add two points
of $Z$ including the centers of any two different labels. The
resulting site would miss both, impossible by the triple bound.
The same conclusion holds across two adjacent full choices since
their complements have a common mixed triple.

Now take the five-sets $S$ using at most one point per pair in
the matching on $P\cup X$. Then $S_P$ is a mixed triple or a
full choice. We want $\mathcal K$ and one additional color to
supply
$$
                         r(S)=1+e(S_X).
$$
Call a site short if its original $\mathcal K$ colors do not
supply this many. Each short site is short by exactly one. This
follows for triples by the bound on $\mathcal B$. For $S_P=p$,
use a disjoint site $q+v$, taking $v$ to be the center of any
label at $S$. If there is no label at $S$, at most $1+e(p)$
families of $\mathcal B$ can serve it. If there is one, that
label is absent from $q+v$, leaving at most $e(p)$ families
of $\mathcal B$ for $S$.

Join short sites when disjoint, calling those using a label
exception sites and the rest ordinary. All ordinary sites use
four points of $P$. Two ordinary sites cannot be adjacent,
since they would require $2+e(P)$ families from $\mathcal B$.
Moreover, if any site under $p$ uses a label, no ordinary site
has $P$-part $p$, by the same $q+v$ bound.

## Recovery using a neighboring exception

Let $T$ have an exception neighbor $S$ with label centered at $v$.
Extend $T_P,S_P$ to opposite full choices $p,q$ respectively.
The label is absent at $p+v$. Thus for every $w\in Z$ different
from $v$, all labels centered at $w$ must serve $q+w$, by the
one spare color bound.

Replace one point of $T_P$ by $v$, leaving the remaining $P$-part
mixed. This is possible for both types of sites. At the resulting
$T'$ the bound on two or three points permits at most $e(T'_P)$
families of $\mathcal B$. No label centered at $w\ne v$ can serve,
by $q+w$. At most $e_v$ labels centered at $v$ can serve since
the label of $S$ is absent. Thus $\mathcal K$ supplies at least
$r(T)$ colors at $T'$. We may transfer them to $T$ in place of
its original $\mathcal K$ colors. Such moves are safe on any
independent set of short sites. In fact $v$ is outside the
matching, so every unshifted matching site disjoint from $T$
is also disjoint from $T'$.

## Choosing the pairs and the moves

Use the [pair choice for two four-blocks](Lower-Two-Fours.md#how-to-choose-the-pairs)
on the labels. List at each label the mixed triples completed by
some pair of $X$ to an exception. Triples of distinct labels have
no common disjoint mixed triple, by the bound at $D+v+w$. These
are exactly the hypotheses used there to pair $A,B$ internally
so that, except for one label, **at most two distinct listed triples
survive**. Pair $X$ arbitrarily.

In the graph on exception sites, all neighbors of any vertex use
the same label. Indeed their $P$-parts extend to full choices
opposite extensions of the common vertex. These full choices
coincide or are adjacent, since the common vertex uses at least
three pairs of $P$. Each edge has two different labels because
one family cannot serve disjoint sites. Thus every nontrivial
component alternates between two labels.

Choose one side in each such component for recovery, avoiding
the excepted label. Give the additional color to the remaining
exception sites, including isolated ones. Give it also to isolated
ordinary sites. Recover each remaining ordinary site having no
neighbor chosen for recovery. All recoveries are independent and
use an exception neighbor as required.

The only losses are ordinary sites adjacent to a chosen exception
site $S$. Such an $S$ has a neighboring exception site, whose
$P$-part extends to the opposite of some full extension of $S_P$.
That opposite cannot occur as the $P$-part of **any** ordinary
site, as seen above. If $|S_P|=4$ this leaves no losses. For
each triple $S_P$ there are two extensions and at most one
remaining opposite, contributing at most four sites, one per
point of $X$. The two surviving triples thus cost at most eight.
This contradicts [ten losses](ten-losses.md#theorem) for
$3+e(X)$ colors and completes the proof.
