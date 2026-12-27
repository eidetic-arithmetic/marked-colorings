# Merging any pair of points in two colors

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Six-point structure on eleven](Eleven-Six-Support.md#theorem) ·
[Seven-point traces](Seven-Point-Traces.md#the-result) ·
[Earlier double count](Eleven-Inverse.md#twelve-doubles-are-necessary)

## The projected union

On twelve points take two intersecting families of five-sets.
Fix any pair $a,b$. Delete every site containing both points,
replace either point in a remaining site by $z$, and retain
each resulting site just once per family. The projected
families on eleven points are intersecting.

If the projected union has at least **360** members, one of
the **original full families** has intersecting traces on
at most seven points. Thus any third intersecting family
leaves at least **90** misses.

This controls any pair, with no transversal assumption. Write
$u$ for the number of ordinary five-sets off $a,b$ in neither
family. Write $v$ for the number of ordinary four-sets with
neither extension in the two families. A strict improvement
on 90 requires
$$
                           u+v\ge103                            \tag{1}
$$
since the projected union has $462-u-v$ members.

### Fourteen doubles

Suppose $a,b$ meet every green site, where green is the third
color. Write $D$ for the ordinary four-sets with both extensions
green. If there are $m\le89$ misses, $u$ of them are ordinary.
Among the $v$ rows above, write $c_i$ for those with exactly
$i$ green extensions. They cost $2c_0+c_1$ further misses.
Consequently
$$
              |D|\ge c_2\ge103-m+c_0\ge14+c_0 .                \tag{2}
$$
In fact one may count only doubles in those $v$ rows. Also
$u$ plus the number of rows with neither extension available
even after enlarging the two colors on these layers must be
at least 103 whenever the enlargements preserve intersection.

## Recovering a full projected color

Resolve overlaps of the projections arbitrarily without losing
any site of their union. By the [eleven-point theorem](Eleven-Six-Support.md#theorem)
one resulting color $A$ is contained in $\mathcal M(U,\pi)$
with at most two sites missing. Here $U$ has size six and
$W$ is the five-set outside $U$. Take all sites with at least
four points of $U$, and those meeting $U$ in one of ten chosen
triples, one per complementary pair. Call this model $\mathcal M$
and the other color $B$.

We show that some color has this property **before** resolving
the overlaps. It is enough to consider a member of the full
first projection outside $\mathcal M$. Every member of
$\mathcal M$ disjoint from it is missing from $A$.

* At zero or one point of $U$ there are at least six such
  omissions, taking five or four points of the unused $U$
  and filling with unused points of $W$. With an unchosen
  triple there are three, using its complement and any two
  unused points of $W$.
* At two points of $U$ there are two forced omissions taking
  all four unused points of $U$ with either unused point of
  $W$. There can be no chosen triple among those four points,
  since using it with both unused points of $W$ would force
  a third omission. In particular $\pi$ is not all triples
  on a five-set.

In the only remaining case those two four-point omissions
exhaust the budget. Use the [deficit count on the ten pair
rows](Eleven-Six-Support.md#two-units-of-loss-and-ten-pair-rows).
There $r_0=|\mathcal M-(A\cup B)|$ and
$\delta=181-|B-\mathcal M|$ satisfy $r_0+\delta\le2$ and
$\delta\ge0$. At most one site with four points of $U$ can
belong to $B$, and even one costs $\delta\ge2$. Since that
would leave $r_0\ge1$, neither omission is in $B$. Thus
$r_0=2$ and $\delta=0$. Because $\pi$ is not all triples on
a five-set, the same count gives every pair row complete in
the majority on $W$, with no omissions at lower $U$-sizes.
Hence $B$ contains that entire majority.

A majority on five points is itself a six-point model after
adjoining an arbitrary sixth point to its support and choosing
all triples on the five. No additional site can be added to
the majority. Indeed every site using at most two points of
$W$ leaves at least three unused there and at least six
unused points in all. Thus the second full projection is
itself such a model, proving the assertion.

## Splitting the point

Use the full color just obtained with its own model, still
denoted by $\mathcal M(U,\pi)$. A deleted member $ab+Q$ in
the original color must meet every ordinary member in its
$U$-trace. In fact put $S=\{z\}\cup Q$ on the projected ground.
Here $|Q|=3$ and **$|S|=4$** since the two points merge.
The trace $S\cap U$ has size at least four or is a chosen
triple. Otherwise there are at least three model members
disjoint from $S$, all ordinary. For $|S\cap U|=i\le2$ take
four unused points of $U$ and one of the $1+i$ unused points
of $W$, giving $\binom{6-i}4(1+i)\ge3$ choices. For an
unchosen triple take its complement and two unused points of
$W$. At most two such witnesses can be missing. This also
handles all intersections involving the deleted layer, since
$z$ represents both points there.

If $z\notin U$ this proves the result with support $U$.
Otherwise let $V=U-\{z\}$ and use the seven points
$V\cup\{a,b\}$. The only possible trouble comes from two
single extensions whose projected traces meet only at $z$.
Their four-sets have at least two points of $V$ each.

For any pair $P$ of $V$ with $z+P\in\pi$, the following
four-sets give single extensions in the full original color,
with at most two four-sets absent in total:
$$
       P+Q\quad(Q\in\tbinom W2),\qquad
       (V-P)+w\quad(w\in W).
$$
Each surviving four-set has a nonempty choice of indices in
$\{a,b\}$. Along a disjoint pair of four-sets these choices
are forced to be identical singletons, by intersection in the
original color.

The graph joining the two displayed sides by disjointness
stays connected after the deletions. Every surviving pair
of $W$ misses a surviving point since it misses three points
initially. Any two surviving points have three common pair
neighbors initially and at least one survives. Thus throughout
this group all original extensions use the same index.

If $P,P'$ are disjoint pairs indexing two groups, their
indices agree too. Choose a surviving $Q$ in the first group.
Among its three disjoint pairs of $W$ some $Q'$ survives in
the second. Apply intersection to $P+Q,P'+Q'$.
These two checks exhaust disjoint $V$-traces, of sizes two
and three or two and two. The original traces therefore
intersect on the seven points. This proves the theorem.

## Local checks

Run `leancap-run python3 -B merged_pair.py` in this directory.
The [checker](merged_pair.py) checks all 1,024 choices of
$\pi$ and each trace in $U$ of a four-set or five-set failing
the model rule. It verifies 32,768 cases at each size. All
960 cases having fewer than three witnesses are at size five
with exactly the two specified omissions. The checker also
verifies connectivity after each of the 121 deletions of
zero, one or two vertices in the last argument.
