# Exchange paths with common payments at arbitrary uniformity

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Paired deletion](Rooted-Crossings.md#the-paired-deletion-test) ·
[Comparison capacities](Meet-Transport.md#adding-the-rows-without-increasing-the-maximum) ·
[Temporary points](Core-Transport.md#a-transfer-between-two-temporary-points-costs-nothing)

A collection of walks may have different lengths, leave the middle
layer, reinsert earlier points and change whole groups in one step.
A single list of paid deletions can support all these walks at once.
The deletion of an original point need only be paid for **before its
first loss**. Later returns can use the intersections at arrival.
Comparisons used along the way need only be counted once across the
entire collection. We give the general rule, a construction from
every time on a walk and a consequence for exchange forests.

## Payments anywhere in the band

Fix a complementary cut on the band of sizes $k$ through $n-k$ of
$N$, $n=2k+h$, $h\ge1$, with all $k$-sets low. Use an increasing
self-dual bit $f$ on the whole Boolean lattice. Fix a root $X$ in
the band, of **either** color. Choose weighted moves
$$
 H_e\longrightarrow L_e,\qquad
 H_e\text{ high},\quad L_e\text{ low},\quad
 L_e\subsetneq H_e,\quad D_e=H_e\setminus L_e\subseteq X,\qquad
 \sum_{e:i\in D_e}a_e=1\quad(i\in X)
$$
with $a_e>0$. Put $Q=\sum_e a_e$, $\epsilon=[X\text{ high}]$. Give
weight $a_e$ to each of $L_e,\bar H_e$. In addition give weight one
to $X$ if low, or **subtract** one at $\bar X$ if high. This signed
measure has weight $2(Q-\epsilon)+1$ in total and load $Q-\epsilon$
on every point. Its excess over that load on $f$ is
$$
              J(f)=f(X)-\sum_e a_e(f(H_e)-f(L_e)).                 \tag{1}
$$
The only possible negative coefficient is at $\bar X$ when $X$ is
high. One unit of moves starting at $X$ suffices to prevent it.

For a pair of sets write
$M_{A,B}(f)=f(A)f(B)-f(A\cap B)$. Call the rule allowing intersection
of $A,B$ a gate, and say it fails on $f$ when $M_{A,B}(f)=1$.
For a set $\mathcal G$ of gates let $B_{\mathcal G}(f)$ be the bit
that at least one fails.

**Closure rule.** Delete any sublist of moves of total weight less
than one. Starting at $X$, allow upward inclusion, every remaining
move and its complementary reversal, and every gate of $\mathcal G$.
If for every such deletion this closure contains two disjoint sets,
then
$$
                 J(f)\le B_{\mathcal G}(f)\le
                    \sum_{(A,B)\in\mathcal G} M_{A,B}(f).           \tag{2}
$$
Indeed $J(f)\le1$. If it is positive, $f(X)=1$ and the moves
violating $f(H_e)\le f(L_e)$ have total weight less than one.
Their mates give the very same violations. All sets in the resulting
closure have bit one unless a gate fails, proving (2). Different
closure proofs may be used for the different omitted sublists. With
no gates this is the [exact paired-cut test](Rooted-Crossings.md#the-paired-deletion-test)
when $X$ is low. If every head is the same high $X$ it recovers
[the facet-list argument](Meet-Transport.md#forcing-a-lost-intersection).

**Price consequence.** Start with arbitrary signed low coefficients
$b$ of load $A_0$ at every point, defect $d_0=\sum b-2A_0$, and
nonnegative capacities $c_g$ satisfying
$$
                  \sum_L b_L f(L)+\sum_g c_gM_g(f)\le A_0 .        \tag{3}
$$
[Signed comparisons](Meet-Transport.md#adding-the-rows-without-increasing-the-maximum)
give such data. Add any collection of constructions (2) with
nonnegative multipliers $\lambda_j$, using capacity $\lambda_j$ at
each distinct gate of construction $j$. If the capacities suffice
and all final coefficients are nonnegative, the result is balanced,
with
$$
    d=d_0+\sum_j\lambda_j,\qquad
    A=A_0+\sum_j\lambda_j(Q_j-\epsilon_j).
$$
Indeed (1)–(3) bound its value on every $f$ by $A$. Every intersecting
subfamily extends to such an $f$ and each point attains $A$. Thus
$d>0$ and
$$
               A_0-rd_0+\sum_j\lambda_j(Q_j-\epsilon_j-r)>0         \tag{4}
$$
exclude a fractional saving in residue $r$. The proof also allows
averages of gate sets and cancellation between signed constructions.
At $A_0=rd_0$ with nonnegative $b$ and $d_0\ge0$, a single
construction with $Q-\epsilon>r$ suffices if it has nonnegative
rows and uses only gates of positive capacity. Take a sufficiently
small multiplier.

## Paths with returns and different set sizes

Here is a sufficient condition for (2). We may use the same
condition separately for each possible omitted list. For each
remaining list take any number of walks
$$
                        X=Y_0,\ldots,Y_l .
$$
These sets may be anywhere on the Boolean lattice. At step $j$ put
$C_j=Y_{j-1}\cap Y_j$. Partition $Y_{j-1}\setminus Y_j$ into any
nonempty pieces, using the empty partition for an insertion.

For each such piece $D$ supply a starting index $a<j$ such that $D$
is contained in $Y_a,\ldots,Y_{j-1}$, and either

* some remaining move, in one of its two readings, satisfies
  $L_e\subseteq Y_a\setminus D$ and $Y_a\subseteq H_e$, or
* $a>0$ and $D\subseteq Y_a\setminus Y_{a-1}$.

In particular with singleton pieces, a point first lost from the
root can use **any** occurrence of its move before that loss.
After a return the second clause applies at the latest arrival.

Select these gates, keeping just the union over all walks.

1. For each piece $D$ and $a<b<j$ take
   $$
                  (Y_b,\ (Y_{b-1}\cup Y_b)\setminus D).            \tag{5}
   $$
2. At each step $j$ combine the sets $Y_{j-1}\setminus D$ over its
   pieces by any binary tree of intersections. Take its internal
   gates, so the output is $C_j$. With no pieces use $Y_{j-1}$.

If the resulting sets, including the $C_j$, include a disjoint pair,
or do so after further selected gates and upward inclusions, then
(2) holds.

Indeed with all selected gates valid, $f(X)=1$ and the remaining
moves respected, induction gives $f(C_j)=f(Y_j)=1$. In the first
clause $f(Y_a\setminus D)=1$ by the move, in the second by
$f(C_a)=1$. Gate (5) passes this assertion to $Y_b\setminus D$
because the second input contains $Y_{b-1}\setminus D$. The binary
tree proves the assertion at $C_j$. Thus the disjoint pair is
impossible. Only the **paid moves** have to cross the cut in the
specified direction.

### Changing the route

A whole part of the propagation for $D$ from $Y_u$ to $Y_v$,
$a\le u<v<j$, may be replaced by an unrelated walk backwards from
$Y_v$ to $Y_u$ through sets containing $D$, neighboring sets meeting
exactly in $D$. For its directed steps $V\to W$ use just
$$
                            (V,\bar W).                            \tag{6}
$$
To see this, call $V$ missing $D$ when $f(V)=1$ but
$f(V\setminus D)=0$. If $V$ is missing $D$ and (6) holds, then
$f(\bar W)=0$ since $V\cap\bar W=V\setminus D$. Also
$f(W\setminus D)=0$ by disjointness from $V$. So $W$ is missing
$D$. This propagates the contrary assumption back to $Y_u$.
No bit needs to be prescribed along the new route. The same argument
passes a missing $D$ at $V$ to a missing $D'$ at $W$ whenever
$D\subseteq V\cap W\subseteq D'$. The replacements are logical
implications using self-duality, so they prove (2) directly even
when the forward closure alone does not show the disjoint pair.

### Fractional sharing

A useful variant does not require a disjoint pair in each separate
test. Keep the same payments and root. Suppose walks force terminal
sets $B_v$ of weights $b_v>0$ using individual sets of moves $P_v$
and gates $\mathcal G_v$. More precisely the proof above gives
$$
 f(X)\le f(B_v)+\sum_{e\in P_v}(f(H_e)-f(L_e))
                          +B_{\mathcal G_v}(f).
$$
Put $b=\sum b_v$, and let $a<b$ be the largest weight of an
intersecting selection of terminals. Suppose
$\sum_{v:e\in P_v} b_v\le(b-a)a_e$ for each move. Then
$$
          J(f)\ \le\
          \min\left(1,\frac{\sum_v b_v B_{\mathcal G_v}(f)}{b-a}\right).
                                                                    \tag{7}
$$
For $f(X)=1$ multiply the walk bounds by $b_v$, sum and use the
intersecting bound. For $f(X)=0$ the assertion is immediate. Each
gate may either pay for the whole test with coefficient one or
pay separately for the walks using it with total coefficient
$\sum_{v:g\in\mathcal G_v} b_v/(b-a)$. In fact take the smaller
coefficient independently at each gate. If any gate charged at one
fails we are done, and otherwise the sum bounds (7).

Testing each point of $X$ shows its terminal star must have weight
$a$. Each individual walk inequality is tight at those points,
as is the total usage bound for each move. Thus no walk can charge
for deleting an original point which occurs in its terminal. With
no gates and ordinary paths this specializes to the
[fan construction](Rooted-Crossings.md#many-exchange-paths-from-the-same-root).

## A construction from every time on a walk

Use sets $H_0,\ldots,H_l$ each partitioned into $q$ blocks. At each
step $j$ remove one whole block $D_j$, inserting another $E_j$
disjoint from $H_{j-1}$. The other $q-1$ blocks stay unchanged.
Each block is nonempty. The sizes may change and points may return.
At either endpoint optionally remove one block outwards. Denote
the two resulting sets by $B_-,B_+$, leaving the endpoint unchanged
where there is no removal. Require $B_-\cap B_+=\varnothing$.

Consider a maximal uninterrupted occurrence of a block. Its left
end is charged if it arrived in a step or was marked for removal
at the initial endpoint. Its right end is charged if it departs
in a step or was marked at the final endpoint. At least one end
is charged, by disjointness. Call the occurrence temporary when
both are charged. For each actual step put
$$
       r_j=[D_j\text{ temporary}]+[E_j\text{ temporary}].
$$

Choose a time $t$ and use $X=H_t$ as a high root. Take one move of
weight one per block $D$ of $H_t$.

* If its occurrence is temporary, take $H_t\to H_t\setminus D$.
* Otherwise take the move deleting $D$ at the unique charged end
  of this occurrence. At an arrival this goes back down to the
  preceding intersection and at a departure it goes down to the
  following intersection.

Require just these moves to go from high to low in the band. They
partition $X$ in the sense of (1). At least one starts at $H_t$
if $l>0$, using the block inserted at $t$ if $t>0$, or the one
departing at step one if $t=0$. For $l=0$ the disjoint endpoint
condition requires a marked block and also gives such a move.
Thus all row coefficients are nonnegative.

Run the two walks outward from $H_t$, including the optional final
deletions. Every block lost by one of these walks has the required
start. For its initial blocks use the chosen move. A nontemporary
one can be lost on only one side and its payment is exactly at the
loss. For any later arrival use the previous intersection. Every
loss is a single piece. The gates (5) are thus needed **only on
temporary occurrences**, from the time slice out to the two charged
ends of an occurrence crossing the slice, or across its whole length
on the appropriate side otherwise. Denote their union by $\mathcal G_t$,
allowing the alternatives (6). Then
$$
       J(f)+\sum_{1\le j\le l:\, r_j=0}
                      M_{H_{j-1},H_j}(f)
                   \le B_{\mathcal G_t}(f).                        \tag{8}
$$

To prove the extra terms in (8), orient the steps away from $t$.
At a step $V\to W$ with $r_j=0$, the departing block has been
present since the root and the new block is never lost on this side.
Its move from $V$ to $V\cap W$ occurs in (1). Subtracting the
displayed $M$ from its payment changes it to
$$
                 f(V)-f(V\cap W)-M_{V,W}(f)=f(V)(1-f(W)).
$$
These are distinct move occurrences. Therefore the left side of
(8) is at most one. If positive it forces $f(X)=1$ and every
modified or unmodified payment zero. The inductive proof still
works. At a modified step we obtain $f(W)=1$ directly, and no later
loss needs this intersection to start a transmission. Propagation
for other blocks uses only $f(W)=1$ at this step. At an unmodified
step the original proof applies. Thus both disjoint ends have bit
one unless a gate fails.

Here $Q-\epsilon=q-1$, giving a strict gain $q-1-r$ in (4) per
unit. In addition to sharing all repeated gates, (8) can *supply*
capacity on the left for other tests. The same summation proves
(3) for the new rows with that extra capacity. In particular cycles
of such payments are allowed if the final capacities and row
coefficients are nonnegative.

## Forests give a bounded family of temporary occurrences

At two spare points write $m=k+1$. The
[exchange forest theorem](Exchange-Forests.md#the-forest-theorem)
gives a complementary path of length $m+g$, $0\le g\le m-2$, with
one change. Rotate in the quotient by complementation to put the
change last, lifting the path with high initial sign. This preserves
the unordered exchange pairs. Delete the last step. The resulting
high walk has ends meeting in one point $p$. Use singleton blocks,
mark $p$ at the first end and make no final mark. Every required
payment is now a high set to a site. The load is $m-1$, giving
gain one at the last residue $r=m-2$.

If point $i$ has degree $2a_i+1$ in the original forest, then
**exactly $a_i$** of its occurrences are temporary. Indeed away
from the last exchange it changes state $2a_i+1$ times, with one
free initial or final occurrence. The two points of the last
exchange change state $2a_i$ times on the high walk. For $p$ the
first occurrence has the initial mark and the last is free on the
right. The other exchanged point is absent at both ends. In all
cases the count follows by alternation. In particular the total
is $g$. Only nonleaves require gates and every high step between
leaves supplies one on the left of (8).

This reduces the obstruction to the following simultaneous test.
For any collection of these walks and choices of $t$, use
nonnegative multipliers, admitting also the routings (6). If at
each gate the total usage on the right of (8) is at most the supply
on the left, a nonzero collection rules out saving, with no separate
price system. Equality price systems may furnish further supply
by (3). A full proof by this method would need such a collection
for every still possible cut, or a way of ruling out their joint
failure by the site inequalities.

## Finite checks of the implications

[The replay](exchange_payments.py) generates all 2,646 increasing
self-dual bits on six points. It checks (8) with every endpoint
marking leaving disjoint ends and at every time, with the initial
blocks fixed up to relabeling.

| Initial block sizes | Allowed new sizes | Steps | Tests |
| --- | --- | --- | ---: |
| $1,1,1$ | $1$ | $0$ through $4$ | 170,208 |
| $2,1$ | $1,2$ | $0$ through $3$ | 37,301 |

There are 7,410 tests with a repeated gate. The replay allows the
direct or endpoint bound independently on each segment for each bit.
It also checks (6) on all 3,367 ordered pairs with nonempty intersection.

For a separate test use the root $0123$ and all four facet payments.
The two paths have common beginning
$$
       0123,\quad 01234,\quad 12345,\quad 01235
$$
and go respectively to $014$ and $235$. At each deletion use
singleton pieces in increasing order, taking starts at the root or
latest return. Merge the faces in that order. The two gate lists
separately admit 25 and 108 positive-excess bits respectively. Their
union uses 15 distinct gates in place of 17 occurrences, and no
positive-excess bit satisfies all of them.
