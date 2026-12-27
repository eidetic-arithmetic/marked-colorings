# A disjointness charge from rows meeting in one point

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The inequality

Use the [eight-four split](Eight-Split.md#preserving-the-common-choice-of-sides)
with core $V$, outside $D$ and 35 chosen rows $K$. In the test on
sites with two outside points, one may now omit **every** triple
of $V$ outside the lower shadow $\partial_3 K$. For example,
if these are the losing four-sets of a maximal intersecting
trace family on $V$, then every triple in $\partial_3 K$ is
also losing.

Use disjoint red and blue lists, both intersecting. First
shift oppositely in $D$, taking the row lists $X_i,Y_i$ as in
the eight-four split. Each core triple tested here is tested on
all six pairs in $D$, so this preserves total coverage there.
For a pair $P\subset D$ let $i(P)$ be the position of the
first outside point absent from $P$ in red order, and $j(P)$
the corresponding position in blue order. Write
$$
 e(F,G)=\#\{(A,B)\in F\times G:|A\cap B|=1\}.
$$
For $Q=D\setminus P$ the total number of misses on $P$ and
$Q$ after these shifts, restricted to triples in $\partial_3 K$,
is at least
$$
 \left\lceil
 \frac{e(X_{i(P)},X_{i(Q)})+e(Y_{j(P)},Y_{j(Q)})}{6}
 \right\rceil.                                             \tag{1}
$$

One may evaluate the right hand side on the **further shifted**
lists in the core, shifting the two colors oppositely as in the
eight-four split. The left hand side still refers to the
first stage. Thus this price can be combined by maximum with
any lower bound on the same two masks on a larger test before
shifting the core, and then summed over three complementary
pairs of masks.

## Proof

Take any ordered $A,B\in K$ meeting in one point. Test
$$
          (B\setminus A)+P,\qquad (A\setminus B)+Q .
$$
The sites are disjoint and their triples belong to the shadow.
Membership in the first product counted in (1) prohibits red
at both sites. Indeed $A$ has a red extension outside $P$
and $B$ has one outside $Q$. Membership in the second product
prohibits blue at both sites. Thus the number missed among the
two is at least the sum of the two membership indicators.
In particular, when both products count the same ordered pair,
both sites must be missed.

Fix a tested triple $T=B\setminus A$ at $P$. The row $B$ is
$T+u$ for some point outside $T$. There is another point
$v$ outside $A\cup B$, and $A$ is the complement in $V$
of $T+v$. Since $K$ chooses exactly one of each complementary
pair, we must have $T+u\in K$ and $T+v\notin K$. If $a$
extensions of $T$ belong to $K$, there are exactly $a(5-a)\le6$
such ordered pairs. The same bound works at $Q$. Summing proves
(1).

Within either color a core shift applies the same ordinary
shift to every row level, by the nested outside segments.
For two levels, any two rows meet both before and after a
shift since their union as row families is intersecting.
An ordinary simultaneous shift cannot increase the number of
ordered pairs meeting in one point. To see this, group rows
of each level by their part outside the two transposed points.
Only groups using exactly one of the two points can affect
the count, and only when each group is a singleton. Aligning
those singletons leaves the intersection unchanged or increases
it. This proves the claim about further shifts.

## Why the estimate is different from the common-row shadow

If all four extensions on each chosen row use red alone,
the two-color common-row terms in the eight-four split vanish.
Here $e(K,K)$ still applies on every pair of masks. For instance
take $K$ to consist of the four-sets using at most two points
of a fixed five-set. Exactly thirty triples have both chosen
and unchosen extensions. Each uses two points of the five-set
and has two chosen extensions. Hence $e(K,K)=30\cdot6=180$
by the same multiplicity count, and (1) forces ninety misses
on those triple tests alone.
