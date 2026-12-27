# Sharp loss with private four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

In a partial proper three-coloring of five-sets on twelve points,
suppose **every miss has a private four-set**, meaning a four-set
in that miss and in no other. Then there are at least **90**
misses. This applies in particular when every miss contains one
fixed point. Majorities on disjoint blocks of sizes $5,3,3$ attain
90 since the misses take the spare point and $2,1,1$ points
respectively. **At equality these are the only possible missed
sites**, up to relabeling. In particular every full proper
three-coloring of five-sets on eleven points has at least 90
four-sets seeing all three colors on extensions. To see this
last consequence directly, the [rainbow-pair theorem](rainbow-pairs.md#general-hypotheses)
gives odd interlacing parity on the family of these four-sets,
and reversibility follows by comparing the three witnesses.

The [private-face parity theorem](Private-Interlacing.md#the-theorem-in-every-rank)
reduces the proof to the following assertion on eleven points $U$.
Take a nonempty family $\mathcal R$ of four-sets and a partial
proper three-coloring on $U$ coloring all their extensions. Write
$P_i(A)$ for the points extending $A\in\mathcal R$ with color $i$.
All three parts must be nonempty. Assume the reversible rule
$$
 t_i\in P_i(A)\quad\Longrightarrow\quad
 B=U\setminus (A\cup\{t_1,t_2,t_3\})\in\mathcal R,\quad
 t_i\in P_i(B)\qquad (1\le i\le3)
$$
for every simultaneous choice. Call $A,B$ a transition. Finally
assume that an odd number of transitions interlace in one order.
Then $|\mathcal R|\ge90$, with equality only for the product of
three layers just described, omitting the spare. Indeed the
private faces supply one such component with a fixed spare.
Each of its members gives a distinct miss on restoring the spare.

## Changing an odd test

A test is a collection of unordered disjoint pairs of four-sets on
$U$ containing an odd number of transitions. For any order and
any set of points at which to switch signs, use the test of pairs
alternating after the switches. Give the first side positive signs
and the second negative signs. Either orientation gives the same
test. The [parity argument](Private-Interlacing.md#parity-within-one-component)
needs only reversibility.

Here is a further change which can be repeated arbitrarily.
For disjoint $D,B$ of sizes three and four respectively, toggle
all four pairs $D+u,B$ with $u$ outside $D\cup B$. This preserves
odd parity. Indeed if $B$ is present there are two transitions
in that list when the four points have colors of multiplicities
$2,1,1$ at $B$, and zero otherwise. If $B$ is absent there are
none. This allows tests that use the actual color profiles more
efficiently than an order test alone.

## Ordered pairs of vertices

Fix a reference member $A$. Rename colors so
$s_i=|P_i(A)|$ are nonincreasing. Use the groups
$A,P_1(A),P_2(A),P_3(A)$ in that order, numbered $0,1,2,3$ with
sizes $n=(4,s_1,s_2,s_3)$. For another member $X$, possibly
$A$, form the intersection matrix between these four groups and
the four groups of $X$ in the same color order. Write the matrix
as $(r\mid p)$ with $r$ the first column. Thus $r$ gives the
shape of $X$ and $p_{ji}$ counts points in reference group $j$
of color $i$ at $X$.

The [checker](signed_pairs.py) lists these matrices, requiring
positive color sums. Several restrictions use the actual coloring.

* If $r_0=4$ the matrix is diagonal.
* If $r_0=0$ and a color occurs on the remaining three points
  at both $A$ and $X$, it occurs there once apiece at the same
  point. Otherwise there would be disjoint witnesses of that color.
* If $r_0=3$ write $X=A-a+u$. The color $i$ of $u$ at $A$
  is the color of $a$ at $X$. A point $v$ outside both, of
  color $j\ne i$ at $A$, has color $i$ or $j$ at $X$.
  Indeed take a transition at $A$ choosing $u,v$ and a point
  $w$ of the third color. At the other end $B$, the witness
  $B+w$ is disjoint from $X+v$.
* If $r_0=2$ and the two points of $X\setminus A$ have distinct
  colors at $A$, both points of $A\setminus X$ use those colors
  at $X$. Choose a transition at $A$ using both points and a
  point $w$ of the third color. The same witness $B+w$ proves
  the assertion. Impose the reverse condition too.

When $X$ chooses representatives from reference groups $t_i$,
its new neighbor $Y$ has shape $v$ determined by
$$
 v_j=n_j-r_j-\#\{i:t_i=j\}.
$$
There are $\prod_i p_{t_i i}$ such transitions.

## The charges

The [certificate](signed_pairs.txt) assigns a charge to each
ordered pair $A,X$ via its matrix. All entries end with their
coefficient in units of $10^{-10}$. A string of digits denotes
a vector in order, starting with group 0 for shapes and with
color 1 for choices. We describe the contribution multiplied by
each coefficient. Contributions with a reference profile $s$
are used only at that profile. The **D** line gives the common
denominator.

* **T** with data $s,r,v,t$ counts transitions out of $X$
  of shapes $r\to v$ with choices $t$, minus those of shapes
  $v\to r$ with the same choices. Both counts include the
  appropriate condition on the shape of $X$. This sums to
  zero over $X$ by reversibility.
* **H** with data $s,I$ uses a nonempty subset of the colors
  specified by three bits. Count two-step walks from $A$ to
  $X$ changing precisely the choices in $I$ on returning from
  the intermediate neighbor. Subtract the number of such walks
  with $X$ as intermediate neighbor instead. Again the sum over
  $X$ vanishes.
* **I** with data described below uses a test. Count the
  expected number of its transitions charged to $X$ and subtract
  $[A=X]$. The sum over $X$ is nonnegative by odd parity.
* **C** with data $s$ contributes $90[A=X]-1$. Assuming
  $|\mathcal R|\le90$, the sum over $X$ is nonnegative.
* **R** contributes $[A=X]$.

For **H** the first count requires both $r_{1:}$ (the last
three entries of $r$) and $p_{0,*}$ to equal the indicator
of $I$. Indeed each changed choice moves one point from
$A$ to the representatives and one from the representatives
to $X$, preserving their colors at the two ends where they
are defined. For each $j\notin I$ choose a common
representative of color $j$ at both $A$ and $X$. Conversely
all these choices work, since the two choices of triples give
the same intermediate neighbor by taking complements. Thus
the first count, under those conditions, is
$\prod_{j\notin I}p_{jj}$. The second count requires
$r=(0,s_1-1,s_2-1,s_3-1)$, exactly the shape making $X$ a
neighbor of $A$. It is then $\prod_{i\in I}p_{0i}$.

For **I** the first field is a word giving the reference groups
of all eleven positions in the order, thus specifying $s$ as
well. The second field is the sign mask with the first position
in the low bit. Number the eleven points from 0 in order of
group, breaking ties by position in the word. Any further fields
before the coefficient have the form `d/b` giving the two bit
masks for a toggle at $D,B$ in this numbering. Choose a uniform
bijection of these abstract points to $U$ preserving reference
groups. To charge each test pair to exactly one end, orient it
in increasing order of $\sum_{j=0}^3 8^j r_j$ for its shape $r$,
breaking ties arbitrarily. For a test pair of ordered shapes
$r,v$, its image is uniform over
$$
              N_{r,v}=\prod_{j=0}^3
               \binom{n_j}{r_j}\binom{n_j-r_j}{v_j}
$$
ordered disjoint pairs. Therefore add to $X$ the number of
transitions out of $X$ of shapes $r\to v$, divided by $N_{r,v}$.
This computes the desired expectation without enumerating
bijections.

## Pairing the two orientations

In addition put one unit of charge on $A,A$ whenever
$s\ne(3,2,2)$. Average the charge $Q(A,X)$ over all ways
of sorting the colors for $A$, using one sorting for all $X$
at a time. On reversing $A,X$ take the transpose of the matrix and sort the colors afresh. With
assertions enabled run

```sh
leancap-run python3 -B signed_pairs.py
```

The checker verifies in integer arithmetic that
$$
                \frac{Q(A,X)+Q(X,A)}2\le 1+10^{-6}.           \tag{1}
$$
It uses $11!$ to clear the denominators $N_{r,v}$, checking
each division, and six for the sorting average. The printed
decimal is only for convenience. The certificate uses all four
profile size inequalities **C** and 45 tests, 16 of them changed
by toggles. There are 11,563 matrices and the largest left side
prints as 1.0000000039.

Assume $m=|\mathcal R|\le90$. The test and size coefficients
are nonnegative. Summing the charges first over $X$ thus gives
at least 90 per reference member by the **R** coefficient, plus
one for each exceptional profile. By (1),
$$
     90m+\#\{A:\text{sorted profile}(A)\ne(3,2,2)\}
                 \le (1+10^{-6})m^2 .
$$
Thus $m=90$ and no exceptional profile occurs. The
[reversible product theorem](Rainbow-Fans.md#a-product-bound-for-reversible-choices)
applies since each coordinate now varies by at most one.
It gives exactly the product asserted above.

## A local product criterion in every rank

One can recognize the product without the numerical check under
an extra condition. In the [general reversible rule](Exchange-Blocks.md#the-reduction)
on $r$-sets, suppose that after any transition $A,B$, exchanging
one point of $A$ with a point outside both sides always gives a
transition to $B$ if the new set belongs to $\mathcal R$. It
suffices, for example, that every disjoint pair is a transition.
This is related to the link argument of
[Sarkaria, *Kuratowski complexes*, §2](https://www.kssarkaria.org/docs/Kuratowski.pdf).

For $a\in A$ let $L$ consist of points $u$ outside $A$ with
$A-a+u\in\mathcal R$. Every transversal $T$ of the parts at $A$
meets $L$ in exactly one point. Indeed at the resulting neighbor
$B$ precisely the representative of the color of $a$ may be
exchanged for $a$ to give another transition. By hypothesis this
accounts for the whole intersection. Varying one representative
at a time shows that $L$ is a union of parts, hence one part.
Thus the color of $a$ is fixed at all neighbors of $A$. The
[fixed-color criterion](Exchange-Blocks.md#the-independent-block)
forces the entire product in a connected nonbipartite system.
