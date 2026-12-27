# How many sites can a cycle avoid at thirteen?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Given $a$ five-sets and $q$ four-sets on thirteen points, there
is a cyclic order in which every prescribed set contains two
consecutive points if
$$
                  a+3q\le26 .
$$
With at least one four-set, **27** in place of 26 also works.
A shorter replay gives 24 and 25 respectively.

Thus four intersecting families on thirteen points **miss at
least 27 five-sets**. If the missing sites can be covered by $a$
individual sites and the extensions of $q>0$ four-sets, then
$a+3q\ge28$. Indeed Schrijver's theorem requires five colors
on the stable sites for any cyclic order.

## Pairing first

As in [the eighteen-site lemma](paired-cycles.md#cycles-through-a-matching),
fix a point $v$ and pair the remaining twelve points. A prescription
containing a pair is already met. Otherwise give it the following
cost, depending on whether it contains $v$.

| Size | Avoids $v$ | Contains $v$ |
|---:|---:|---:|
| 5 | 2 | 1 |
| 4 | 3 | 2 |

A cycle completing the six pairs can meet every remaining
prescription of **total cost at most twelve**, or eleven for
the shorter replay. We prove this finite assertion below.

For a uniform pairing, the probability of retaining a $k$-set
of paired points is $2^k\binom6k/\binom{12}k$. Thus the expected
cost of a five-set is $16/33$, that of a four-set $48/33$,
in both columns. If $a+3q\le26$ the expected cost is less than
thirteen. At $a+3q\le24$ it is less than twelve.

For $q\ge1$ choose $v$ outside one prescribed four-set and use
a uniform pairing hitting that four-set. Among the 10395
pairings of the twelve other points, 5355 hit the four-set.
For a $k$-set of paired points, let $r$ count its points inside
that four-set. Subtract from $2^k\binom6k/\binom{12}k$ the
probability of retention with the four-set also retained, or
count directly as follows.

For each of the six possible first edges inside the four-set
use probability $1/11$ for that edge. It contributes zero if
its ends both lie in the $k$-set. Otherwise on the ten points
left, count retention with the same formula, using $k$ or
$k-1$ according to whether the edge misses the set or meets
it once. Subtract the contributions of the three ways of pairing
the four-set internally, each with probability $1/(11\cdot9)$.
Use zero for any internal edge in the $k$-set, and otherwise
use the retention probability on eight points for $k-r$.
Divide by $5355/10395$.

For $k=3,4,5$ and all $0\le r\le\min(k,4)$ these probabilities
give expected costs at most $64/119$ for a five-set and at most
$186/119$ for a four-set. The latter is less than $3\cdot64/119$.
The first four-set costs zero. If $a+3q\le27$ this leaves at
most $24\cdot64/119<13$ in expectation. For $a+3q\le25$ the
corresponding bound is $22\cdot64/119<12$.

With an additional pair or triple take the free point off it
and prescribe one internal edge uniformly. The [conditional
costs](two-surpluses.md#when-centers-coincide) are at most
$16/21,2$ for a site and four-set respectively beside a pair,
and $16/27,12/7$ beside a triple. Thus the longer check works
if $16a+42q<273$ beside a pair, or $112a+324q<2457$ beside
a triple.

## Covering all completions

Run `leancap-run bash replay-cycle-cover.sh 12`, omitting the
argument for the shorter calculation. The proof in
[cycle_cover.cpp](cycle_cover.cpp) gives the six pairs labels
$\{2i,2i+1\}$, $0\le i<6$, and $v=12$. Enumerate every ordering
of the six pairs after $v$, up to reversing the order, and every
choice of the leading point of each pair. These are
$6!\,2^6/2=23040$ cycles. For each of the 832 possible retained
prescriptions store the cycles on which it is stable as a bit
set. Only seven edges need checking since no prescription
contains a pairing edge.

A counterexample is a cover of all cycles by these bit sets
within budget. Repetitions cannot help. For each candidate
$i$ with cost $c_i$, let $g_i$ count how many of the $N$ cycles
still uncovered it covers. With budget $b$ remaining compute
$$
    U(0)=0,\qquad U(t)=
       \max\big(\{0\}\cup\{g_i+U(t-c_i):c_i\le t\}\big).
$$
This upper bounds the number of cycles coverable for cost $t$
even allowing repeated charges for the same cycle. Reject if
$U(b)<N$.

Among members of a putative cover choose one maximizing
$g_i/c_i$. Necessarily
$$
         b g_i\ge N c_i,\qquad g_i+U(b-c_i)\ge N .
$$
Try every choice meeting both bounds. Retain only candidates
with current ratio at most that of the choice, then recalculate
the gains after removing its cycles. Ignore zero gains. Stop
when there is no budget, checking at every prefix that at least
one cycle is still uncovered.

Each endpoint has a bit string recording its memberships in
previous choices. Orient pairs by increasing string, taking
the first end if the strings agree and the new prescription
uses that pair. Among pairs with identical ordered strings sort
the choices of endpoint or neither. These permutations preserve
the previous prescriptions individually, hence also every
earlier ratio cut and the set of remaining cycles. Thus the
test `representative` cannot remove all solutions.

The prefix counts include the root through the last nonempty level.

| Budget | Prefixes |
|---|---|
| 11 | 1, 4, 97, 4163, 96113, 1035796, 2622753, 57132, 155 |
| 12 | 1, 4, 106, 5786, 252144, 4867941, 41252292, 95781861, 2406450, 2592 |

No prefix covers all completions within budget. The same
checker treats [seven pairs on fourteen points](paired-fourteen.md#theorem).
