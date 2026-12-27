# Keeping a common name at a damaged column

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a [minimum-mass first failure](heavy.md#theorem) on five-sets
with **six positive points** and $n\ge28$. A unit $y$ cannot
center a class whose exceptions all contain the same **four
ordinary points** $Q$. In particular no $M_{40}$ occurs at a
unit. The proof uses no upper bound on the other five weights.

The [earlier erasure](rainbow-erasure.md#result) requires the
one-mark sites to remain intact and the ordinary memberships to
come from the original cover. Here we can lose several one-mark
payments and change some ordinary memberships. The same trace
$Q$ accounts for both changes.

## The five-mark lemma with losses

In the [five-mark theorem](five-squares.md#theorem) keep the
site $T$ of all five marks and all sites with at least two
ordinary points. On some ordinary four-sets $Q$ we may reduce
the demands at $Q+i$ by one for a set of **at least two**
different marks $i\in T$. Call these columns short. Require
that at a fixed $Q$ all its short columns share a name after
trimming. This name may depend on $Q$.

Then the theorem still gives disjoint ordinary four-sets $X,B$
with the same list of three outside names, and the same distinct
ordinary names on $X+v,B+v$ as $v$ runs over the other ordinary
points. Here the list uses the actual trimmed palettes, including
the reduced ones.

Indeed all the complementary comparisons at a pair opposite
a triple are unchanged. The use of a site with just one mark
in the local arguments is as follows. In each argument the
available set $N$ consists of the $W+1$ names at $T$ and two
outside names, where $W$ is the weight of $T$. An active
four-set has all its column names in $N$.

* In [three disjoint triples](five-blocks.md#using-one-disjoint-four-set)
  take the triple $A$ with opposite active four-set $Q$. We
  need a name occurring on at least five of the ten sites
  $A+i+j$. If $Q$ has no short columns the original count
  applies. Otherwise the shared name can occur on at most
  **one** of those ten sites, since the pair must contain
  every short index. If all other names occur at most four
  times the total is at most $4|N|-3$, short of $4W+10$.
  This gives the same starting point for the three labels.
* In the [odd walk argument](turn-palettes.md#five-marks-and-arbitrary-weights)
  the nine fixed columns at a triple leave, for each of three
  triangle points $i$, just its own group of $w_i$ names at the
  opposite $Q+i$. An intact such column needs $w_i+1$. If all
  three are short their shared name would have to belong to
  three disjoint groups. This also gives the contradiction in
  the [four-set graph](fourset-graph.md#selection-and-contradiction),
  the [selection with witnesses](crossing-pairs.md#a-three-coloring-of-the-witness-triples)
  and the [common-list version](five-majority.md#theorem).

The remaining uses of four-sets only use their subtraces,
the lists of names actually present and disjointness. In
particular the [opposite-list exclusion](pair-preferences.md#two-steps-from-a-prescription)
still holds since each occurrence counted on the four-set
uses at most three marks. The [square fillings and final
coupling](five-squares.md#only-the-sphere-on-three-names-remains)
therefore give the assertion.

## Erasing the sixth mark

Enlarge the colors to maximal classes. Write $F$ for the class
in the result. Every pair of $y$ with a point of $Q$ is a
transversal, so $F$ serves $Q+y$. Let $C$ be all other names
at $Q+y$. It is nonempty. Run [ordered repair](repair.md#exceptions-through-a-common-trace)
with those names, then erase $F$ and the unit at $y$.

Every addition to a remaining class is of the form $Q+u$ and
uses a name in $C$. All drops contain $y$. Every remaining
shortfall is one unit at $Q+i$ for a mark $i$ in the other five
marks $T$. Indeed the survivors are tight and already carried
all the original names at $Q+y$. There must be at least two
survivors. With none we have a smaller mass, and with one the
exchange of any ordinary point of $Q$ for $y$ gives the
[last repair](repair.md#exceptions-through-a-common-trace).
Write $H$ for the surviving indices.

Thus every name in $C$ still serves $Q+y$ and every $Q+i$ for
$i\in H$. Trim to demand away from the shortfalls. Choose
$c\in C$ as the ordinary name at $Q+y$ and keep it in every
short column. We have $n-9+W$ remaining names where $W$ is the
weight on $T$. Apply the lemma with $m=n-5$ ordinary points,
including $y$. Take $X,B$ as there. Put
$$
 R=[n]\setminus(T\cup X\cup B),\qquad R_0=R\setminus\{y\}.
$$
Write $c_v$ for the name at $X+v,B+v$ for $v\in R$ and $P$
for the other $W+4$ names. Each name of $P$ occurs inside
both $T\cup X$ and $T\cup B$. Every $X+i,B+i$ uses only $P$
by comparison with the opposite side extended by $v$.

## Ordering after the transfers

For $v\in R_0$ take as the family of $c_v$ its **repaired**
family if $v\in Q$, its **original** family otherwise. These
choices have two properties.

1. Each contains $X+v,B+v$. In fact if $v\notin Q$ a new
   membership at $X+v$ would require $X=Q$ and $c_v\in C$.
   But $Q+i$ for $i\in H$ would then be disjoint from $B+v$
   in the repaired color. The other side is identical.
   Every repaired membership of $c_v$ inside $R_0\cup T$
   also belongs to the chosen family. If it were new and
   $v\notin Q$, then $Q\subseteq R_0$ and $c_v\in C$, again
   impossible by $Q+i$ opposite $B+v$.
2. For any nonempty $D\subseteq R_0$, some chosen family
   indexed by $D$ has a member missing $D$. If $D$ misses
   $Q$ use the original cover and delete $D$ and its indexed
   colors if the assertion fails. If $D$ meets $Q$, instead
   use the repaired cover. Every shortfall and every addition
   meets $D$. Thus if the assertion fails, none of the
   repaired colors indexed by $D$ can serve off $D$ and
   their deletion again gives a smaller saving. Both
   restrictions have at least thirteen points.

Consequently we can [order the indices](rainbow-erasure.md#ordering-only-original-ordinary-points)
of $R_0$ by taking at each step such a witness avoiding all
the points still to be chosen. It meets $X$ and $B$, leaving
at most three predecessors in $R_0\cup T$. Join the index to
those predecessors. A site inside $R_0\cup T$ using any
indexed name must contain its index by comparison with $X+v$,
so that index belongs to $R_0$. By property 1 the site must
also meet its witness. Thus independent sites use only $P$,
and no ordinary five-set in $R_0$ is independent.

## The damaged four-set and the two sides

No independent site inside $R_0\cup T$ is short. Otherwise
$Q\subset R_0$ and $c$ serves the site. The name $c$ cannot
be in $P$. Indeed $Q+y$ is ordinary and misses at least one
of $T\cup X,T\cup B$. Thus $c$ is indexed, a contradiction.

If neither side is $Q$, the [four-group argument](rainbow-greedy.md#two-fours-and-a-triple)
applies to the first fourteen points of $R_0$. There are at
least $n-14\ge14$ such points, and all sites used in both
forbidden configurations are intact.

Finally suppose $X=Q$ after interchanging sides if necessary.
Then $y\in B$, since otherwise $c=c_y$ and $B+y$ misses the
short site $Q+i$. In particular $|R_0|=n-13\ge15$.
Every $B+j$ avoids the name $c$, by using an $i\in H$
different from $j$. Also every site in $R_0\cup T$ whose
marked part does not contain $H$ avoids $c$.

Partition $T$ into a pair **not containing $H$** and three
singletons. Use those four groups as labels, extending greedily
to the first fifteen ordered points by avoiding the labels of
the at most three predecessors. Each group has at most four
ordinary points. The four counts are therefore $4,4,4,3$.
Take three ordinary points in the pair group with its two marks,
four in each of two size-four singleton groups with their
respective marks, and $B+j$ for the remaining mark. These
disjoint sites all use only $P\setminus\{c\}$, yet they need
$W+4$ names. This finishes the proof.
