# Choosing one side of the deficient sites

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The displacement test](Rainbow-Transfers.md#two-errors-on-a-single-exchange) ·
[Forcing a blank split](Blank-Forced.md#the-concentration-theorem)

## A list obstruction in every rank

Use the setting of the [concentration theorem](Blank-Forced.md#the-concentration-theorem)
on $2k+2$ points. Thus the hypothetical saving meets demand
$d+e(C)$ at every $k$-set, with $2d+1$ free names and $e_i$
different names assigned to point $i$. Assume the following
site condition, which holds in the absence of mixed errors.

> Whenever two disjoint sites both have displacements, all
> their displaced names are assigned to a single common spare.

Use $D=\{C:f(C)<d\}$, where $f$ counts the original free names
on a site. Apply [two-name descents](Blank-Forced.md#reduction-to-lists-on-three-colors)
to the free lists only, leaving three colors. The list at a
site off $D$ has length $\min(3,f-d+1)$, by the lower bound
and the union bound there. No restrictions on tricolored splits
are made.

On $D$ join disjoint sites and let $D^*$ consist of the
nonisolated vertices. At $C\in D^*$ write $j(C)$ for the
point of its displacements, necessarily unique. Form a graph
on the **assigned names**. Join two names when they are used
as displacements on two disjoint sites of $D$. Thus the graph
is a union of graphs within the individual points. If these
graphs are bipartite, take **any** bipartition of their
nonisolated parts. This hypothesis is automatic if every
$e_i\le2$.

Let $S$ consist of those sites of $D^*$ displacing names of
the first part. Each site of $D^*$ uses just one part, since
all its displaced names have a common neighbor. Both $S$ and
$D\setminus S$ are intersecting.

**There is no proper three-coloring of the sites outside
$D\setminus S$ using the reduced free lists off $D$ and
arbitrary colors on $S$.** In particular each choice of the
parts, including independent reversals of connected components,
gives a list obstruction.

## Two missing names at one index

Otherwise give $D\setminus S$ the fourth color. Take an
[ordinary rainbow pair](rainbow-pairs.md#general-hypotheses),
writing the sites as $A_i=A+i$, $B_i=B+i$, where $A,B$
are disjoint $(k-1)$-sets and $i$ ranges over the four remaining
points. The colors are the same on either side at each index,
distinct at different indices. Write $x$ for the fourth-color
index.

Call a site high if $f\ge d+1$. The sites $A_x,B_x$ both have
displacements. For each point of a displacement of $A_x$, at
least one opposite $B_i$, $i\ne x$, contains it. Every such
$B_i$ is high since it lacks the displaced name and can have
no displacement. The same holds with the sides reversed.
Two high sites cannot be disjoint by the total of $2d+1$
free names. Thus there is exactly one high index $j$, the
same on both sides. In particular the displacements of
$A_x,B_x$ are at $j$, since a point of the opposite core
would force three high sites.

Write $u,v$ for the two remaining indices. At least one
of $A_u,A_v$ is in $S$, since otherwise their two different
free colors are forbidden at $B_j$, which has a list of
size at least two. Likewise at least one of $B_u,B_v$
is in $S$. Hence $A_x,B_x$ are nonisolated in $D$, by the
sites in $S$ across from them.

Take $A_u\in S$ by symmetry. Its displaced names are at
$j$ by disjointness from $B_x$. They are in the first
part, whereas those at $A_x$ are in the second. Hence
$B_j$ lacks at least **two** names assigned at $j$ and
has no displacement. Its list contains all three colors.
Consequently $A_v$ also belongs to $S$. But neither
$B_u$ nor $B_v$ could then belong to $S$, a contradiction.

## A single forbidden color at each site

For $C\in D^*$ put $j=j(C)$ and $H=U\setminus(C+j)$.
Any disjoint site avoiding $j$ is a facet of $H$.
Every $C-a+j$, $a\in C$, is disjoint from some neighbor
of $C$ in $D$ and contains its displaced point $j$, so is
high. Its list excludes all colors on the facets of $H$.
Thus among the disjoint sites avoiding $j$ there are no high
sites, and the nonempty lists all have the same singleton
color, if present. Denote that color by $\psi(C)$, leaving
it undefined if all facets of $H$ belong to $D$. Every
disjoint site containing $j$ is high.

In particular $C$ has at least two color options after avoiding
the original singleton lists. At a high site $T$, all its
neighbors in $D^*$ displace names assigned **in** $T$.
If there are any such neighbors, $T$ has no displacement,
so the number of distinct names thus displaced is at most
$f(T)-d$.

For each name $a$ of the graph collect the defined values
$$
             Q_a=\{\psi(C):C\in D^*\text{ displaces }a\}.
$$
Pick any pair $P$ of free colors after descent. In **some
connected component** of the name graph both parts must
contain a name $a$ with $P\subseteq Q_a$. Otherwise choose
the first part separately in each component so that each
of its names can be assigned a color of $P\setminus Q_a$.
At each $C\in S$ choose the assigned color of any one of
its displaced names. This never blocks a singleton list.
At a high $T$ of list length two, all neighbors in $S$ use
at most one color by the distinct-name bound. At a list
of length three they use at most two. Choose an unblocked
color at each site off $D$. Their original lists are proper,
so the choices give precisely the forbidden coloring.

At $d=1$ the conclusion holds with $P$ **all three** free
colors. Indeed $f(T)-1$ is then strictly less than the
list length at every high site. Thus in the case
$d=1,\ e_i\le2$, a saving forces a point $j$ of weight two
where **both** its names see all three colors in this test.

## Where distinct prohibitions can meet

Fix a point $j$ and two $C,C'\in D^*$ displacing there.
If $C,C'$ have Johnson distance one then their defined
prohibitions agree. Indeed $H=U\setminus(C+j)$ and
$H'=U\setminus(C'+j)$ share a facet $B$. If $B$ has a free
color after the reduction and erasure on $D$, it gives both
prohibitions. Otherwise $B$ belongs to $D$, displaces at $j$,
and is contained in the $(k+2)$-set $H\cup H'$ avoiding $j$.
The complement is high, so all surviving free colors in
$H\cup H'$ agree. Thus three distinct prohibitions at one
name require at least three sites, pairwise at Johnson
distance at least two.

There is a stronger constraint at distance two. Suppose
$C,C'$ have distinct defined prohibitions, and put
$Z=H\cap H'$, of size $k-1$. Then **every $Z+t$ avoiding
$j$ belongs to $D$**. In fact $H$ contains a neighbor of $C$
in $D$ displacing at $j$. For any $t\notin H+j$ the
complement of $H+t$ contains $j$, is disjoint from this
neighbor and so is high. The same single-color bound as
before holds throughout $H+t$. Thus any surviving color
of $Z+t$, for any $t\notin Z+j$, must be $\psi(C)$ and
also $\psi(C')$, impossible.

In this last argument the two prohibitions still agree when
one uses different displaced names at the common point,
provided some $Z+t$ off $j$ survives. This makes it possible
to test the obstruction using just the free lists and the
assigned points before choosing individual names.

### Connected witnesses

In the test with $Q_a$ one may separate the occurrences of $a$
on $D^*$ into connected components using Johnson steps of
distance **at most two**. In the conclusion a name on each
side must have a **single such component** exhibiting all the
specified prohibitions. Indeed one may choose the free color
separately in each component. At a high site any two occurrences
disjoint from it are contained in a common $(k+2)$-set and
hence belong to the same component. The bound on blocked colors
is unchanged. The bipartition in this version still concerns
the original names.
