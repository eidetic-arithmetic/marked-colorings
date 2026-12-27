# Excluding two four-blocks by moving colors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [single empty core notation](Lower-Single-Empty.md#theorem).
Suppose $z=1$, $m=2$, $|P|=8$ and the points of $P$ can be split
into two four-sets $A,B$, each contained in its own larger core.
This is **impossible**. In particular the two larger cores cannot
have sizes $44$. We need no maximality or weight bound.

Write $U=P$ and $Z=Y\setminus U$. For $u\in U$ there are $e_u$
singleton families centered at $u$, for $v\in Z$ there are $1+e_v$.
These are the original families giving the indicated singleton cores
on restriction to $Y$. Let $R$ be the original family giving the empty
core. Write $\mathcal K$ for the other $2+e(X)$ families, including
the two giving the larger cores.

We will pair up $X,A,B$ internally and work on the five-sets $S$
using at most one point in each of the six pairs. These sites lie in
$X\cup U$. Write $S_U=S\cap U$ and similarly for other subscripts.
A full choice $P_0$ in $U$ uses one point per pair there, with
opposite $P_0^*=U\setminus P_0$. A site uses a full choice or three
points of one, hence always meets both blocks. For disjoint sites,
their $U$-parts extend to opposite full choices, by deciding each
pair separately.

Our goal on this matching is to use $\mathcal K$ and **one** more
color for demand
$$
                       r(S)=1+e(S_X).
$$
We will permit at most eight losses in total, contradicting
[ten losses](ten-losses.md#theorem) with the weights on $U$ set
to zero.

## What a singleton family can do

Call use of an original singleton family at a site missing its center
an exception. First, each member $E$ of $R$ and each exception $E$
at a center in $U$ satisfies
$$
          (|E_A|-1)_+ + (|E_B|-1)_+ \ge 2 .                 \tag{1}
$$
Indeed every five-set in $U$ missing at least one point of each
block requires $R$ and all singleton families at its points. If (1)
fails, at least five points of $U\setminus E$ can be taken using at
most three per block. In the exception case we can include the
center. This gives a forbidden disjoint member.

Let $D$ be any mixed triple of $U$, meaning it meets both blocks.
At $D+v+w$ with distinct $v,w\in Z$, only the singleton families
at the five points are possible, by (1) and the block sizes. Hence

* at most **one** of those singleton families can be absent.     (2)

At $P_0+v$ with $v\in Z$ the singleton families at its points are
exactly as numerous as the demand. Thus

* if one is absent then $P_0+v$ must be in $R$.                 (3)

Both rules use that the sites lie in $Y$, where the indicated
singleton centers are compulsory for their families.

At any matching site $S$ there is at most one exception. In fact
extend $S_U$ to a full choice $P_0$. If any of two distinct
exceptions have centers in $U$, then (1) gives $S_U=P_0$,
so those centers lie in $P_0^*$. Choose a mixed triple of $P_0^*$
containing all such centers, and two points of $Z$ containing any
remaining centers. This contradicts (2) since the resulting site
misses $S$. Also an exception at $S$ forces
$$
                      P_0^*+v\in R                           \tag{4}
$$
by (3), taking $v$ to be the center if it lies in $Z$ and **any**
point of $Z$ otherwise. Thus $S$ itself cannot use $R$ in this case.

Consequently if $\mathcal K$ supplies less than $r(S)$, it is
short by just one color, since at most $e(S_U)$ singleton families
can be used at their own centers. Call the short sites of the two
possible kinds $R$-sites and exception sites according to the
family making up that unit.

## How to choose the pairs

Before fixing the matching, for each singleton family $i$ centered
in $Z$ list all mixed triples $D$ such that $D$ together with some
two points of $X$ belongs to $i$. For distinct families $i,j$ and
a triple from each, there is no mixed triple in $U$ disjoint from
both. Otherwise add two distinct points of $Z$ including the two
centers, which may coincide, to contradict (2).

There are two types of triples according to the block containing
two of their points. For triples from different families

* if both double the same block, their pairs there must be disjoint,
  since otherwise one point of that block and two of the other are
  still free;
* if they double different blocks, the triples must be disjoint,
  since otherwise two points of one block and one of the other
  are free.

We can therefore pair $A,B$ so that **apart from one family** at
most two distinct listed triples survive, where survival means
taking at most one point per pair. Indeed, if a type occurs in
different families, its doubled pairs are two complementary pairs
in their block, since every pair from either family must avoid every
pair from the other. No third family can occur. Use those pairs to
remove that type entirely. Do this in both blocks if both types
occur in more than one family. If at most one family now remains, the
claim follows. Otherwise each type was confined to just one family,
say $i$ doubling $A$ and $j$ doubling $B$. Their triples are
cross-disjoint. If $i$ uses two or more different single points of
$B$, all triples of $j$ have the same doubled pair, which can be
removed. Otherwise $i$ uses a fixed single point of $B$, and its
doubled pairs avoid at least one fixed point of $A$ used by $j$.
Any pairing of $A$ leaves at most two such pairs, as required.
Pair $X$ arbitrarily.

## Recovering a unit from a neighbor

Join short sites when disjoint. Suppose $T$ has an exception
neighbor $S$. Choose opposite full choices $P_0,Q$ extending
$S_U,T_U$ respectively. Use $v$ from (4), so $Q+v\in R$.

Replace one point of $T_U$ by $v$ to give a new site $T'$.
If the exception at $S$ has its center $u$ in $U$, keep $u$
whenever it belongs to $T$. In that case we will need $u\in T$,
which always holds when $T$ is an $R$-site by (1), since then
$T_U=Q$ and $S_U=P_0$. Below we only apply the rule for a center
in $U$ when $T$ is an $R$-site.

At $T'$ neither $R$ nor an exception centered in $U$ is possible
by (1). An exception centered at $w\in Z\setminus\{v\}$ would
force $P_0+w\in R$ by (3), since $P_0+w$ misses $T'$. This is
disjoint from $Q+v\in R$, impossible. One of the singleton
families at the points of $T'$ is unavailable because it contains
$S$, disjoint from $T'$. Hence at most $e(T'_U)+e_v$ singleton
families can serve $T'$. It follows that
$$
            \mathcal K\text{ supplies at least }r(T)
                            \text{ colors at }T'.
$$
We can give these colors to $T$ in place of its original
$\mathcal K$ colors. For any genuine matching site disjoint from
$T$, the shifted $T'$ is still disjoint from it, since $v\in Z$.
Thus this move is safe on any independent collection of short sites.

## Coordinating the moves

First consider only the graph on exception sites. Two adjacent
vertices have exceptions from different families with the **same**
center in $Z$. Indeed (4) forces two opposite full choices with
one point of $Z$ added to each into $R$. Their added points must
coincide for every allowed choice. Also all the neighbors of one
vertex in this graph use the same exceptional family. To see this,
extend the $U$-parts of two neighbors to full choices opposite
extensions of the common vertex. The two choices for the neighbors
can differ in at most one pair, since the common vertex uses at
least three pairs. Their complements have a common mixed triple.
Add two points of $Z$ including the common center. Two distinct
families would violate (2).

Each nontrivial connected component therefore alternates between two
families. Choose one side in each to recover by the move above using
a neighbor in that component, avoiding the one family excepted in
the pairing argument. Give the additional color to **all** remaining
exception sites, including the isolated ones. This is independent.

For an $R$-site with no neighbors, use the additional color.
For one with neighbors but none chosen for recovery, recover it by
the move using any neighbor. These recoveries and the previous ones
are jointly independent, since $R$-sites are pairwise intersecting.
Only $R$-sites adjacent to chosen exception sites remain unpaid.

For each chosen exception site $S$, it has a neighbor in the
exception graph, giving by (4) some full choice $P_0\supset S_U$
with $P_0+v\in R$. This rules out every unpaid $R$-site with
$U$-part $P_0^*$. Thus if $|S_U|=4$ there are no adjacent $R$-sites.
For a fixed triple $S_U$, there are just two possible full extensions,
and at least one of their opposites has been ruled out for **all**
$R$-sites. The remaining opposite occurs at most four times, one per
point of $X$. There were at most two surviving triples outside the
excepted family, so the loss is at most eight. This proves the
theorem.
