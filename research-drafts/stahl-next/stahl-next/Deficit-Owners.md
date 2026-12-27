# Where a stationary shared error can occur

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Simultaneous requests for bits](Frequent-Owners.md#simultaneous-requests-for-bits) ·
[The typical assignment](Typical-Assignment.md#the-result) ·
[Private errors](Private-Errors.md#the-interval-for-all-good-pairs)

## The owner set for the fifth threshold

Use a sequence of marked savings with equalized monotone
complementary extensions on $KG(2n,n-1)$, and suppose the
first distance $t$ attaining excess at least five satisfies
$t/\sqrt{n\log(2n)}\to\infty$. Write $H(X),T(X),\sigma_i$
for the residual word, retained errors and shortages of the
[typical assignment](Typical-Assignment.md#the-result).

For every fixed $D$ there is a set $K$ of
$(\log(2n))^{O(1)}$ points, including all short points,
with the following properties. **At every distance**, for a
uniform ordered pair $X,Y$ there, the conclusions hold except
with probability at most $n^{-D}$.

* At either vertex there is at most one error owned outside
  $K$.
* At $E(X,Y)\le-2$, every error owned outside $K$ at
  either vertex is on a moving point and is correct at the
  other vertex. In particular **all shared errors have owners
  in $K$**.
* At $E(X,Y)\le-3$ there are no errors owned outside $K$
  at either vertex.

There is also a set $Q$ of $(\log(2n))^{O(1)}$ names owned
in $K$ such that at either vertex at most two errors are
outside $Q$. At a deficit of at least two there is a shared
stationary error outside $Q$. If one end has an error owned
outside $K$, all its other errors except this one shared
stationary error belong to $Q$.

For the last assertion increase the rarity exponent in the
[private error lemma](Private-Errors.md#the-interval-for-all-good-pairs)
so that its private names avoid $Q$. This is possible since
all names added to $Q$ in the construction below have error
probability at least $n^{-O_D(1)}$. We may enlarge exceptional
exponents throughout by two to cover the extra test.

## Several roles at once

We prove a stronger profile statement. Take any joint law of
a fixed number $h$ of middle sets $X_1,\ldots,X_h$, each
uniform. No independence or symmetry of the joint law is
needed. Apart from mass at most $n^{-B}$ for fixed $B$, the
samples can be partitioned into polylogarithmically many
classes as follows. Each class has its own bounded sets
$K_0,Q_0$ of points and error names, respectively. The short
points and all owners of $Q_0$ belong to $K_0$. Record for
role $a$ the fixed data
$$
 H_a=H(X_a),\qquad F_a=T(X_a)\cap Q_0,\qquad X_a\cap K_0 .
$$
Write $U_a=T(X_a)-Q_0$, and let $u_a,v_a$ count its members
owned in and outside $K_0$, respectively. Then
$$
                   v_a\le u_a,\qquad u_a+v_a\le 2 .            \tag{1}
$$
For any two roles, allowing repetitions, put
$s_i=1-2[i\in X_a\triangle X_b]$ and form
$$
 \begin{aligned}
 M_{ab}={}&d_H(H_a,H_b)-\sum_{i\in X_a\triangle X_b}\sigma_i
        +\sum_{c\in F_a\triangle F_b}s_{i(c)}\\
       &+\sum_{j\in(a,b)}\ \sum_{c\in U_j,\ i(c)\in K_0}s_{i(c)} .
 \end{aligned}
$$
Here $i(c)$ is the owner and the two occurrences of a repeated
role are both counted. Then
$$
            \boxed{-1+v_a+v_b\le M_{ab}\le4-v_a-v_b.}         \tag{2}
$$
Thus one treats the unrecorded names on the inside as separate
at each end. On the outside one can choose the better sign for
every unrecorded occurrence at once, for either bound. Only the
class-specific $K_0,Q_0$ are used in (2).

## Requests under an arbitrary coupling

We detail the variation on [simultaneous requests](Frequent-Owners.md#simultaneous-requests-for-bits).
Start with any event $A$ of joint probability at least
$n^{-B'}$. For a sample from $A$ let $J$ be a set of at most
$M$ points, and $P$ a set of at most $M$ names. Suppose
$$
  \max_i\Pr(i\in J\mid A)\le\eta/\log(2n),\qquad
  \max_c\Pr(c\in P\mid A)\le\eta ,
$$
for sufficiently small $\eta=\eta(B',M)>0$.
Take independent samples from $A$, retaining role $a$ of the
first and role $b$ of the second. Each sample requests bits
on its $J$ from the retained role in the other sample. The
request functions may differ between the samples.

There are two subevents of $A$ of probability $n^{-O(1)}$
each such that every cross pair meets both requests and the
$J$ sets are disjoint, as are the $P$ sets. To check this,
for any event $S$ of probability at least $n^{-L}$ the
conditional distribution of either role on $S$ has relative
entropy at most $(L+2)\log(2n)$ against $2n$ independent fair
bits. Indeed a single atom has probability at most
$n^L/\binom{2n}{n}$. By the chain rule, the mean deficiency
from full entropy after projecting onto the $J$ of an
independent sample from $A$ is at most $\eta(L+2)$, by
revealing in fixed point order. The mean variation distance
is at most $\sqrt{\eta(L+2)/2}$.

Use this first with $S=A$ for a probability at least
$3p/4$ of the first sample meeting the second's request,
where $p=2^{-M}$. Group the second sample by its points and
requested bits, ignoring groups of unconditional probability
below $n^{-B'-M-2}$, of relative mass $o(1)$. For each other
group the first success is determined by the first sample.
Apply the same variation estimate with the group as $S$.
The joint success probability in this group is at least $p$
times the first success probability there, less
$\sqrt{\eta(B'+M+4)/2}$. Averaging and excluding intersections
of the two lists of each kind leaves a positive constant.
Partition both samples by point sets and requested bits, fix
responses on the opposite sets and randomly two-color the
names, requiring red on the first and blue on the second.
As in [the rectangle extraction](Frequent-Owners.md#from-two-corners-to-two-large-families),
there are only polynomially many point patterns and every
disjoint pair of name sets survives with probability at least
$2^{-2M}$. This proves the claim.

Project these subevents to their retained roles. Each has at
least its original probability in uniform middle-layer measure.
The [distance concentration argument](Private-Errors.md#choosing-close-and-distant-representatives)
gives both a cross pair within distance less than $t$ and one
at distance greater than $n-t$. Thus the upper bound four and
the lower bound minus one are available for cross comparisons
at prescribed bits.

## Building the classes

Discard irregular samples, where any $|T(X_a)|$ exceeds the
absolute bound in the typical assignment. Use the
[frequent point and name extraction](Frequent-Owners.md#extracting-a-frequent-axis-or-name)
on all roles together. Start with the short points in $K_0$
and $Q_0$ empty. For the request test take
$$
       P=\bigcup_a U_a,\qquad J=\{i(c):c\in P\}-K_0 .
$$
Use $M$ a fixed bound for both list sizes and $B'=B+2$.
Split to fix all the recorded data as well as the number of
unrecorded errors on each point of $K_0$ in each role and
each $v_a$. Discard classes below mass $n^{-B'}$. Stop in
classes meeting the two probability tests. Otherwise test
membership in $P$ or $J$ of one violating name or point.
On a positive answer add the point to $K_0$, or add the
name to $Q_0$ and its owner to $K_0$, and refine the data.
On a negative answer leave the records unchanged.

Only $2M$ positive answers can occur along a branch, since
each adds a name or point of an actual error in at least one
role. Each negative answer reduces mass by a factor at most
$1-\eta/\log(2n)$. Hence branch length is $O(\log^2(2n))$,
and there are polylogarithmically many nodes by recording the
positions of the positive answers and the bounded refinements
on those answers and at the root. This bounds all discarded
mass as claimed. Every name added has error probability at
least $\eta n^{-B'}/h$ at a uniform vertex by the union bound.

At a stopping class request identical bits to the respective
retained roles on their $J$ sets. On the close cross pair,
the [excess identity](Private-Errors.md#the-interval-for-all-good-pairs)
gives $M_{ab}+v_a+v_b\le4$ since the unrecorded names are
disjoint, with stationary outside owners. Request opposite
bits and use the distant pair to get
$M_{ab}-v_a-v_b\ge-1$. This proves (2). Taking $a=b$ gives
(1) since $M_{aa}=2u_a$ and the counts are integral.

## The cost of a moving exterior error

In the original sample let $b_+$ and $b_-$ count shared
unrecorded errors on stationary and moving inside owners,
respectively. Let $k$ count shared errors on outside owners
plus those errors appearing at just one end whose outside
owner is stationary. Then exactly
$$
  M_{ab}-v_a-v_b=E(X_a,X_b)+2(b_+-b_--k).                    \tag{3}
$$
A shared outside error contributes zero in the actual excess
and minus two in the left side. A one-sided outside error
costs the same difference just when stationary.
At deficit at least two we need $b_+\ge1+b_-+k$. If either
$v$ is positive, (1) gives $b_+\le1$. Thus $b_+=1$, $k=0$
and the deficit equals two. In particular every outside error
is unshared and on a moving point.

Take $h=2$ and mix uniformly over distances $0,\ldots,n$,
using a uniform ordered pair at each. Use $B=D+3$ and take
$K,Q$ to be the respective unions of the class lists.
The outside-error restrictions survive enlarging $K$.
The exception at any one distance costs at most an additional
factor $n+1$. Together with the private test above this proves
the stated conclusions.
