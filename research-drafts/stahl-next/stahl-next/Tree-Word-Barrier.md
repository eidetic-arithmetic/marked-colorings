# What the signed word identities forget

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Tree law](Tree-Errors.md#the-law) ·
[Geodesic projection](Tree-Retractions.md#a-uniform-projection-to-geodesics) ·
[Prescribed visits](Tree-Visits.md#fixing-actual-vertices-in-their-order-of-visit)

## An exact extension with arbitrary geodesic words

The signed tree formula gives a positive mass to alternation.
Keeping alternate visits projects to the uniform measure on
geodesics. Why does this fail to give positive mass to a
one-change geodesic directly? Here is a limitation of retaining
only the colors and times of visits.

Let $m\ge2$, $l=2m-1$. On a word of length $a$ use the
twisted rotation
$$
                   (v_0,\ldots,v_{a-1})
                     \mapsto(v_1,\ldots,v_{a-1},-v_0).
$$
A word records the signs at visits to a complement, leaving
off the last visit whose value is $-v_0$. Let $P$ be **any**
probability law on sign words of length $m$ invariant under
twisted rotation. This holds for a uniformly sampled geodesic
in any antipodal signing by rotating the exchanges.

There is a signed law of total mass one on length $l$ words
$h$, invariant under twisted rotation, with all these properties.

1. Reading every other sign from $h_0$ up to $h_{l-1}$ gives
   exactly $P$.
2. The number of disagreements with a fixed alternating word
   has exactly the fair binomial law, even before identifying
   the two orientations.
3. All the gap relations from Stokes on sign moments stated
   [below](#the-stokes-relations) hold. In particular the
   signed law assigns mass $2^{1-l}$ to the two alternating
   words together.

Take $P$ uniform on the twisted orbit of an alternating
word of length $m$. In its antiperiodic continuation each
block of $m$ signs contains at most one equal adjacency.
For $m\ge4$ there is no constant run of $m-1$ visits,
even after rotation. Thus all three properties coexist
with failure of the desired conclusion **at the word level**.
This supplies no coloring of the Johnson graph. The constraint
that a visit to the same set must read the same sign on
different paths is missing.

## The signed density

Extend $h$ by $h_{i+l}=-h_i$. Write $s_j=h_{2j}$ with
$j$ taken cyclically modulo $l$. This is a bijective
change of coordinates, and the number of disagreements
of $h$ with the alternating word starting positive is
exactly the number of minuses in $s$. Twisted rotation of
$h$ is an ordinary rotation of $s$ followed by global
negation.

Write $P_b$ for the first $b$ coordinates of $P$ in law.
For a cyclic word $s$ let $s[j,b]$ be the consecutive
$b$-block starting at $j$. Set
$$
   \mu(s)=2^{-l}\left(1+\sum_{j=0}^{l-1}
       \left(2^m P(s[j,m])
                  -2^{m-1}P_{m-1}(s[j,m-1])\right)\right).       \tag{1}
$$
The two terms for any $j$ have the same total mass.
This law is invariant under ordinary rotation and global
negation since $P$ is invariant under global negation.

Test (1) against a nonempty product of distinct coordinates
of $s$. Only blocks containing the entire support can
contribute, by averaging over the remaining independent
fair signs. If the support fits inside an $m$-block, it has
a unique shortest containing arc, since $l=2m-1$. Every
containing block reads its moment the same way by stationarity
inside $P$. There is exactly one more containing $m$-block
than containing $(m-1)$-block, by placing the shortest arc
within each. Hence the moment is the corresponding moment
of $P$. This proves property 1 by expansion in sign monomials.
All moments whose supports do not fit vanish.

To prove property 2, test against $\prod_j(1+t s_j)$.
Every pair of block contributions in (1) cancels. Indeed for
$v$ drawn from $P$, twisted rotation gives
$$
 \mathbb E\prod_{i=0}^{m-1}(1+t v_i)
  =\mathbb E(1-t v_0)\prod_{i=1}^{m-1}(1+t v_i)
  =\mathbb E\prod_{i=1}^{m-1}(1+t v_i),
$$
where the last equality follows by averaging the first
two expressions. The last $m-1$ signs have law $P_{m-1}$.
Thus the test gives one, the value for independent fair
signs. The coefficients determine the entire count law,
by dividing by $(1+t)^l$ and using $(1-t)/(1+t)$
as variable.

## The Stokes relations

Choose $k$ distinct visits starting at zero and write
$a_1,\ldots,a_k$ for their positive cyclic gaps, including
the last gap to $l$. Keep $d_i=\lceil a_i/2\rceil$ fixed
and let $S$ index the odd gaps, so
$$
             a_i=2d_i-[i\in S],\qquad |S|=q=2\sum_i d_i-l .
$$
Let $M(S)$ denote the moment of the $k$ signs of $h$ at
these times. For the tree law the [gap calculation](Tree-Visits.md#moving-a-long-gap)
gives
$$
       \sum_{b=0}^q(-1)^b M(D\setminus\{i_b\})=0
       \qquad (D=\{i_0<\cdots<i_q\}\subseteq[k]).              \tag{2}
$$
Indeed multiply the prescribed-visit equations by the
product of the signs at those vertices and sum. The
actual distances must be $d_i$ for any contributing term.

The law (1) satisfies (2) for every choice. A support in
an $m$-block of $s$ corresponds exactly to visits with
**one** odd gap in $h$. In one direction, traverse the
block in steps of two and close the remaining gap of
odd length. Conversely start just after the unique odd
gap and traverse the other gaps in steps of two. The
length traversed is at most $l-1$, so the visits fit.
Negations when crossing $l$ affect only the sign of the
moment. Therefore if $q\ge3$ all these moments vanish.

When $q=1$ the moment is that of $P$ at the visits with
cyclic gaps $d_i$, independent of which gap was odd.
Indeed this follows from property 1 with the odd gap
last, since $\sum_i d_i=m$. Rotating the starting visit
forward past $b$ selected visits multiplies the product
moment by $(-1)^b$ in both laws by twisted rotation.
Thus it follows in every position, proving (2).

In particular all the relations obtained by applying
Stokes to products of powers of $A$ with **diagonal sign
tests** at the intervening visits are respected. Expand
each test into a constant and a multiple of the sign.
Remove constant tests by combining the adjacent powers
of $A$. Since $dA=-A^2$, differentiating an even power
gives zero and differentiating an odd power $a$ gives
$-A^{a+1}$. The remaining relation is just (2), with
alternating signs at the odd gaps of the differentiated
word. The constant test throughout gives zero on
differentiating $A^{l-1}$.

Consequently even the full set of these relations leaves
the projected word law free. A way forward is to retain
the [incidence forest](Tree-Visits.md#the-incidence-forest)
of the actual sets on at least three odd gaps. Those
are exactly the moments erased by (1).

## Almost all visits can look independent

One can make the obstruction agree with the independent
fair signs on **every** set of up to
$$
                       m-2-\lceil\log_2 m\rceil
$$
geodesic visits, for $m\ge4$. The same degree of independence
then holds for the signed extension, by the moment computation
above. In particular low-order moments from a single path
can miss the whole obstruction, even when their order grows
linearly with the dimension.

A successful word $v$ has just one change on appending
$-v_0$. The $m$ letters consist of an initial run of
$v_0$ followed by copies of $-v_0$, with that second run
possibly empty. On this promise one can compute the product
$\chi(v)=\prod_i v_i$ by querying $v_0$ and using binary
search for the length of the first run among $m$ possibilities.
Run this same decision tree on **all** inputs, returning one
of the signs also on inputs that break the promise. Call
its output $g(v)$. Its multilinear degree is at most
$d=1+\lceil\log_2 m\rceil$, by writing each leaf indicator
as a product of at most $d$ factors $(1\pm v_i)/2$.

Hence
$$
                         2^{-m}(1-\chi(v)g(v))                 \tag{3}
$$
is nonnegative and gives zero weight to every successful
word. Every monomial in $\chi g$ has degree at least $m-d$,
since multiplying by $\chi$ complements its support.
In particular (3) has total mass one and all its nonempty
moments of order below $m-d$ vanish. Average over twisted
rotations and reversals. Success is invariant, and signed
permutations preserve this independence. This gives the
claimed $P$. A constant run of $m-1$ visits would itself
force success, since only two edges in the antiperiod
could change sign and the number of changes must be odd.

[Integer replay](tree_word_barrier.py) checks the symmetrized
construction for $4\le m\le9$, including the projection,
the binomial law, the vanishing moments and the support of
the full Walsh transform on cyclic blocks. Run
`python3 -B tree_word_barrier.py`. The four columns give
$m$, the guaranteed independence order, the number of
signed words and the number with negative weight.
