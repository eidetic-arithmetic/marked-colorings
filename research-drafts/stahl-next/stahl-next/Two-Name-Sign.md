# Two-step bounds force a monotone sign on the entire cube

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Astra developed
the flag and pair arguments. The proof uses normalization on each
flag, separate cancellation of negative marks and a sort of two
whole names. Sol checked the proof.

[Common core theorem](Junta-Descent.md#the-exterior-consists-of-exact-stars)
· [Exterior edges](Residual-Clauses.md#the-residual-instance)
· [The one-unit target](Stahl-After-Five.md#the-unrestricted-problem-in-one-normalization)

## The sign theorem

On a finite nonempty set $K$ let $e_i$ be **signed integers** of
sum $W$. Use a palette of $W+1$ names. Each name has an increasing
self-dual indicator on $2^K$. Thus the list $P_X$ increases with
$X$ and $P_{K-X}$ is its exact complement. Write
$$
       d_X=1+e(X)-|P_X|,\qquad d_X+d_{K-X}=1.
$$
Assume
$$
 -1\le d_X\le2,\qquad
 d_X-d_Y\le1\quad (X\subset Y,\ |Y-X|\le2).                      \tag{1}
$$

**Theorem.** The Boolean function $g(X)=[d_X\le0]$ is increasing
and self-dual. In particular a step $0\to1$ of the integer
$d$ is impossible. Individual increases of $d$ on either side
of the cut are allowed in the hypotheses.

We first give the coloring consequence. The proof of the
arithmetic assertion follows it.

## No saving with two unrestricted names and increasing core predicates

Let $n=2k+2$, $e_i\ge0$, $W=e(N)$ and mark only points of a
core $K$ of size at most $k$. Suppose $W+1$ names are increasing
self-dual predicates on $K$, read at the intersection of a site
with $K$. Give **two further names complete freedom on the actual
$k$-sets**. Demand $1+e(S)$, with disjoint lists on disjoint sites.
There is no such coloring.

The same holds if the prescribed occurrences of each of the first
$W+1$ names have pairwise intersecting nonempty traces on $K$.
Extend that trace family to a maximal intersecting family of
nonempty subsets. It is increasing and self-dual, so this only
adds safe occurrences. For an empty core with this trace
hypothesis the only usable names are the two unrestricted ones,
insufficient by the ordinary Kneser theorem.

**Proof.** Every trace $X\subseteq K$ is feasible. The two names
must meet the positive part of $d_X$ on all its lifts. This gives
$d_X\le2$ and by complementation $d_X\ge-1$. If $X\subset Y$ with
$|Y-X|\le2$, the exterior parts at traces $X,K-Y$ can be made
disjoint. Their sizes sum to
$$
                      |N-K|-(2-|Y-X|).
$$
Hence $d_X+d_{K-Y}\le2$, which gives (1).

The sign theorem gives a single crossing $X\to X+p$ on every
permutation chain from $\varnothing$ to $K$. The two traces
$X,K-(X+p)$ both have demand one by (1). On either trace all
lifts use the same one of the two residual names, after trimming
the residual lists to size one. Indeed every two neighboring
exterior sets in the same fiber, differing by one exchange, have
a common disjoint exterior set on the other side by the single
unused point. The exchange graph is connected. The two constant
readings are opposite.

The name at the lower endpoint is invariant under exchanging
adjacent points of the permutation. If the crossing changes, it
lies in the affected square on both chains. The lower endpoint
of **at least one** crossing lies below the upper endpoint of
the other, at distance at most two. If the two crossings are
on different levels of the square use its bottom and top.
The disjoint lifts for this comparison show that the first
lower reading differs from the reading at the complement of the
second upper endpoint. Thus both lower readings agree. Since
adjacent exchanges generate all permutations, reversing the order
preserves the reading. Reversal takes the lower endpoint to the
complement of the old upper endpoint and reverses the reading,
a contradiction.

**Scope.** A name merely determined by the trace of $S$ on $K$
need not have intersecting traces. Two disjoint traces leaving
at least three points of $K$ unused cannot be tested against one
another by disjoint lifts. For intersecting traces the conclusion
is exclusion in every rank with $|K|\le k$.

## Proof of the sign theorem

Suppose there is a counterexample and minimize the number of
names among all counterexamples on this $K$. Cancel any name
that is a full star at $i$ by subtracting one from $e_i$ and
deleting the name. This leaves every $d_X$ unchanged. Thus no
name accepts a singleton, since an increasing self-dual predicate
accepting $\{i\}$ is the star there. We may also make any change
preserving increasing self-duality and contracting values $2$ to
$1$ and $-1$ to $0$ in complementary pairs. This preserves the
whole sign function and (1). Indeed a violation of the two-step
bound would require different signs and a larger drop across
them.

Any negative mark is impossible. If $e_n<0$ then for
$B\subseteq K-n$, $d_B-d_{B+n}\ge1$ and the one-step bound forces
equality. The two-step bound now gives $d_{B+p}\ge d_B$ for
$p\in K-(B+n)$. Hence $d_B\ge d_\varnothing=1$ on this cube,
and $d_B+d_{(K-n)-B}=2$ forces constant one there. The sign
would simply be membership of $n$.

By the singleton bound $d_{\{i\}}\le2$ all positive marks are
one. Let $T$ consist of the $t$ marked points and $U=K-T$.
If $t=0$ the sign is increasing, so $t>0$. We have $t+1$ names.

### Two lists for each marked mask

Fix $B\subseteq T$. The lists $P_{B+V}$ for $V\subseteq U$ are
linearly ordered. Any two-step addition in $U$ gains at most one
name by (1). Hence adding $U$ in a permutation gives a sequence
of single gains and pauses. Swapping two consecutive additions
cannot change the order in which names enter. Every $V$ occurs
as a prefix, proving the claim.

Define lists $L_B\subseteq R_B$ as follows.

* If $d_B\le0$, use $P_B$ for both.
* If $d_{B+U}\ge1$, use $P_{B+U}$ for both.
* Otherwise take the lists on the two sides of the step
  $1\to0$ of $d$ in this flag. Thus $|L_B|=|B|$ and
  $R_B=L_B\cup\{c_B\}$.

In every case $R_{T-B}$ is the complement of $L_B$.

**Both maps are increasing.** For $C=B+p$, if $d_B\le0$ or
$d_{C+U}\ge1$ both inclusions follow directly from the original
lists. If the flag at $B$ crosses at $V\to V+u$, then
$d_{C+V+u}\ge0$ by (1). Thus
$$
                 R_B\subseteq P_{C+V+u}\subseteq R_C .
$$
The second inclusion follows from the order on the flag if $C$
also crosses. When $d_C\le0$ the demand must stay zero along
$C\to C+V+u$, so the lists there coincide. With no crossing at
$C$ this gives the inclusion for $L$ as well. Complementing gives
both inclusions for the reverse situation and the remaining
inclusion for two crossing flags. In the last case
$d_{B+U}\ge1$ and $d_C\le0$, the one-step bound forces
$d_{B+V}=1$, $d_{C+V}=0$ for all $V$, so the lists are constant
on each flag and the claim follows.

Replace $P_{B+V}$ by $L_B$ on positive demand and $R_B$
otherwise. This is increasing in the unmarked coordinates.
Across marked additions the two inclusions just proved suffice
except when a nonpositive demand becomes positive. There the
first list can only shrink, and the second only grow, from
their original values. Complementation persists. All changes
of $d$ contract $2$ to $1$ or $-1$ to $0$, as is seen on each
of the three types of flag. Thus the normalized system is still
a minimum counterexample.

If $c\in L_{\{p\}}$ for a marked point $p$, the new list at
$\{p\}$ contains $c$, giving a cancellable star. Hence each such
$L_{\{p\}}$ is empty. By the definitions this requires the
original $P_{U+p}$ to be empty. In particular $d_{U+p}=2$,
so (1) implies positive demand on **every** trace with one,
two or three marks, by adding at most two marks and using the
monotonicity in the unmarked coordinates. Traces without marks
are positive as well. All the normalized lists on these masks
are independent of $V\subseteq U$.

Consequently $t\ge8$. Up to six marks there would be a positive
complementary pair. At seven the sign would be ordinary majority
on the marked points.

## A maximal star on pairs

Among the minimum counterexamples with fixed lists independent of $U$ on masks of size at most three, take one maximizing the number $D$ of marked pairs through one point carrying one fixed name. On the marked pairs each name gives a star or at most three edges of a triangle, since disjoint pairs cannot share a name. Each marked pair needs at least one fixed name by $d\le2$. As $\binom t2>3(t+1)$ we have $D\ge4$. Every name therefore covers at most $D$ pairs. Choose a name $c$ at $p$ with $D$ neighbors $H$. Write $P,d$ for this counterexample.

We will merge pairs of names toward some point $q$. For two names $a,b$, use their union and intersection respectively on sets through $q$, and intersection and union respectively elsewhere. This preserves all counts, self-duality and the independence just imposed. For monotonicity the only test needed is that if a set avoiding $q$ has either name it has both after adding $q$. It suffices to check one implication from $a$ to $b$, since the reverse follows by complementation. In particular any two names on a common pair through $q$ can be merged toward $q$.

### A missing occurrence propagates

If $c$ is absent on a trace containing $p$ only when its demand is two, replace $c$ by the full star at $p$. This changes demands only from two to one and on opposite traces from minus one to zero. Cancellation would contradict minimality. Thus take
$$
 A=\{p\}\cup S\cup V,\qquad S\subseteq T-\{p\},\quad V\subseteq U,
 \qquad c\notin P_A,\qquad d_A\le1
$$
with $a=|S|$ minimum. Here $S\cap H=\varnothing$, $a\ge1$, and $d_A=1$ since deleting a member of $S$ gives demand two by minimality, then the one-step bound applies. Consequently $P_A$ has $a+1$ names.

**Every name on $qr$ for $q\in S,r\in H$ belongs to $P_A$.** Otherwise let $b$ be such a missing name. It differs from $c$ by the star structure. Adding $r$ gains both $b,c$, so $d_{A+r}\le0$. By the two-step bound this forces $d_{A-q}\le1$, contradicting minimality.

### The last row count

Thus the $a+1$ names of $P_A$ cover all edges from $S$ to $H\cup\{p\}$ and all pairs inside $S$. If $a=1$, say $S=\{q\}$, both names are on $pq$ by independence of $V$. Merge them toward $q$ to get at least $D+1$ edges, impossible.

For $a\ge2$ counting pairs gives
$$
             (a+1)D\ge a(D+1)+\binom a2,
             \qquad D\ge a(a+1)/2>a .
$$
For each $q\in S$ at least one of these names must cover two edges from $q$ into $H\cup\{p\}$ because $D+1>a+1$. On this bipartite graph such a name is confined to that row. Pick one per row. Each row still needs at least one more edge, so the one spare name covers an edge from every row, necessarily to the same point $r\in H\cup\{p\}$. Thus each selected name covers precisely the $D$ edges to points other than $r$. No such name can cover any additional pair. The spare must therefore cover all pairs inside $S$ as well, possible only if $a=2$. Write $S=\{q,z\}$. The spare covers the whole triangle $qzr$.

One of the two row names occurs at $\{q,z,r\}$. If $r=p$ both do by independence of $V$. Otherwise $c$ is absent there as a set without $p$ carrying $c$ would need every point of $H$. Adding $p$ gives $c$ and both row names. All three cannot be new by the one-step bound. Say the row at $q$ was already present. A trace avoiding $q$ and carrying the spare must contain both $z,r$. Adding $q$ therefore gives the row name. By the merging rule the spare and this row can be merged toward $q$, strictly increasing $D$. This final contradiction proves the sign theorem.
