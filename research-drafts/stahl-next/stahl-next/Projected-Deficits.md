# Growing faces inside the set of deficits

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The local deficit and the distant comparison](Four-Unit-Copies.md#many-witnesses-of-the-deficit) ·
[Growing faces](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates) ·
[Loss of witnesses](Growing-Priorities.md#the-cost-of-disappearing-words)

## The second distance

In every complementary monotone extension of a saving at
demand $1+e(S)$ on $KG(2n,n-1)$ the first distance $q$
of excess at least four satisfies
$$
                       \boxed{q\ll\sqrt{n\log(2n)}}.              \tag{1}
$$
Equivalently a deficit occurs within $O(\sqrt{n\log(2n)})$
of the diameter. This is for **three** extra labels.
The weights are arbitrary nonnegative integers.

More generally take $2sn+3$ binary labels on the $n$-cube
opposite at antipodes with edge bound $2s+1$. Write
$E(x,y)$ for the excess over $2s$ times input distance.
Suppose $E\le3$ at distances below $q$, where $1\le q\le n$.
For any fixed set $I$ of one or two axes let
$$
        A=\{y:E(y^I,y)\le-2\},\qquad \alpha=|A|/2^n ,
$$
where superscripts indicate flipped axes. Then, if $\alpha>0$,
$$
                       q\ll\sqrt{n\log(2n/\alpha)} .             \tag{2}
$$
The [polynomial density theorem](Four-Unit-Copies.md#many-witnesses-of-the-deficit)
supplies such a cube and such an $I$ with $\alpha\ge n^{-O(1)}$
in every actual extension after equalization. This yields (1).

There are two steps. Color the deficit set with polynomially
many colors so that even **changing one name** in an error
list does not permit a distant copy of the same color.
Then project the corners of one color onto the axes still
outside the growing face. The appropriate distribution is
uniform on the **support** of this projection. Missing
neighbors make the projected support denser as axes are
removed. Its logarithmic density pays for those neighbors.

## A small coloring for every omitted error simultaneously

Assume $q\ge8$. Use the [assignment and the excess
formula](Four-Unit-Copies.md#comparing-to-a-distant-copy-after-forgetting-one-error)
there. Thus $T(y)$ is the set of erroneous retained names,
$H(y)$ the reading of all remaining names, $\sigma_i$
the shortage on axis $i$, and $i(a)$ the axis owning name $a$.
For an integer $K\ll n/q$, $K\ge n/q$,
$$
           |T(y)|,\quad \operatorname{length}(H),\quad
           \sum_i \sigma_i \ \le K .
$$
For $J$ the moving axes between $u,v$,
$$
 E(u,v)=d_H(H(u),H(v))-\sum_{j\in J}\sigma_j+
     \sum_{a\in T(u)\triangle T(v)}(1-2[i(a)\in J]).             \tag{3}
$$
In particular $E\ge0$ above distance $n-q$ by complementation.

Put $M=2(K+1)^2$. Give each retained name $a$ an independent
uniform value $h(a)$ modulo $M$. Keep $y\in A$ if for **every**
$a\in T(y)$,
$$
    h(a)\ne h(b)\qquad
          (b\in T(y^{I\cup\{i(a)\}}),\ b\ne a).                 \tag{4}
$$
There are at most $K^2$ comparisons. Thus some choice keeps
at least half of $A$. Fix this choice. On the survivors
record the following data.

* Record the bits on $I$ and the size of $T(y)$.
* For $H(y)$ record the parity of its weight and the sum
  of the indices of its ones modulo $2K+1$, indexing from
  one. Two such readings differing in at most three positions
  with equal data are identical. An even difference of two
  positions would change the index sum, whether adding,
  removing, or trading a one.
* Record $\sum_{a\in T(y)}i(a)$ modulo $n+1$ and
  $\sum_{a\in T(y)}h(a)$ modulo $M$, numbering the axes
  from one.

Fix a largest part $B$ of this partition. Its measure
$\beta$ is at least $\alpha/n^{O(1)}$. We claim that for
$y,y'\in B$,
$$
 \left.
 \begin{array}{c}
       H(y)=H(y')\\
       |T(y)\triangle T(y')|\le2
 \end{array}
 \right\}
          \quad\Longrightarrow\quad d_H(y,y')\le n-q+3.        \tag{5}
$$

Otherwise put $x'=(y')^I$. All axes of $I$ still move
from $x'$ to $y$. If the error sets agree then (3) gives
$E(x',y)\le E(x',y')\le-2$, impossible since $d_H(x',y)>n-q$.
Otherwise $T(y')$ loses one name $a'$ and gains one name
$a$ to give $T(y)$. The two checksums force a common owner
$j=i(a')=i(a)$ and $h(a')=h(a)$.

If $y_j\ne y'_j$, then $j\notin I$. The contribution of
errors owned by $j$ in (3) was nonnegative for $x',y'$
and is nonpositive for $x',y$. Every other contribution
can only decrease. This again contradicts $E(x',y)\ge0$.

If $y_j=y'_j$, put $z'=(y')^{I\cup\{j\}}$. The extra
step, if needed, gives $E(z',y')\le-1$ by the edge bound.
All axes of $I\cup\{j\}$ move from $z'$ to $y$. The
increase in (3) from replacing $y'$ by $y$ is at most
$$
                2\big([a\in T(z')]-[a'\in T(z')]\big).
$$
This is nonpositive by (4) at $y'$ and the hash equality.
Now $d_H(z',y)>n-q$ contradicts $E(z',y)\le-1$.
This proves (5).

## Words on a projected support

Mark at $y$ the short axes and the owners of $T(y)$, at most
$L=2K$ axes. Take an axis set $P$ of size $t<q$. Write
$S_P$ for the projection onto the remaining $n-t$ axes of
those $y\in B$ whose marks avoid $P$. Use **all** these
clean witnesses above each $v\in S_P$.

Two witnesses over the same $v$ differ only at unmarked axes.
By (3) the sum of their $H$ distance and their $T$ distance
is at most three. Hence their $H$ readings coincide by the
index and parity tests, and their error sets are at distance
at most two by equal size. Write $\mathcal T_v$ for the
family of these distinct sets.

We need a choice and a positive integer rank $f_P(v)$.
For one or two sets use their entire unordered family as
choice and their number as rank. For three or more, use
the unique center of their radius-one ball as choice and
rank three. Tag the choices by rank. Indeed any three
distinct words with pair distances two have a unique
common neighbor, by translating one to zero.
Four can fail to share that neighbor only in the pattern
$0,ij,ik,jk$ after translation, with distinct $i,j,k$.
Equal original weight excludes this, since each of the
three pairs would have to contain exactly one old one.
Thus every further word shares the center. Use also the
common $H$ reading in every choice. Outside $S_P$ give
rank zero and an empty choice.

On the projected cube every class of the **nonempty**
choices has diameter at most $n-q+3$. Indeed witnesses
above two vertices making the same choice agree on $H$,
and their error sets are at distance at most two, even
when the center itself is absent. Apply (5) and project.

Keep at most three witnesses at each occupied vertex,
one for each set when there are fewer than three, and
any three with distinct sets otherwise. On adding an
outside axis $j$ to $P$, call the vertex hit when one of
these witnesses marks $j$. If it is not hit, its rank
cannot drop at the projection to the new cube. Equality
of positive ranks preserves its choice. This uses only
the three retained sets for rank three.

## Counting the density and the rank together

Use uniform measure on the whole projected cube and put
$$
         p_P=\Pr(v\in S_P),\qquad Z_P=\mathbb E_v f_P(v),
                \qquad p_P\le Z_P\le3p_P .
$$
For a fixed $j\notin P$ put $P'=P\cup\{j\}$. Let $u_j$
be the probability of a hit at a uniform projected vertex.
Let $v_j$ be the probability that a uniform projected vertex
has positive rank and its $j$-neighbor makes a different
choice, allowing the empty choice there. Then
$$
             Z_{P'}-Z_P\ \ge\ \tfrac12 v_j-8u_j.                \tag{6}
$$
Indeed in a fiber of two old vertices with no hit the new
rank is at least their maximum. If the choices differ, it
exceeds their average by at least $1/2$. For different
ranks this is immediate. With equal ranks equality to
their maximum would preserve both choices. Fibers with
a hit have probability at most $2u_j$ and can lose at
most three units each.

At fixed $P$ average over a uniform outside $j$. Counting
marks on the three witnesses and using the [mean internal
degree bound](Growing-Faces.md#mean-degree-and-diameter)
on the positive choice classes gives
$$
 \mathbb E_j u_j\le\frac{3L}{n-t}p_P,\qquad
 \mathbb E_j v_j\ge\frac{q-3-t}{n-t}p_P .                       \tag{7}
$$
Note that we count even edges leading out of the support.
Those edges increase the mean rank when no witness is hit.

Suppose $q\ge 16$ and $q\ge 192L$. Otherwise (2) follows
already from $L\ll n/q$. For $t<\lfloor q/4\rfloor$ the
average of (6) over $j$ and the bounds in (7) give
$$
       \mathbb E_j Z_{P'}
             \ge Z_P+\frac{q}{8n}p_P
             \ge \left(1+\frac{q}{24n}\right)Z_P .             \tag{8}
$$
Indeed $(q-3-t)/2-24L\ge q/8$. At each step choose one
axis attaining at least this average. At $P=\varnothing$
we have $Z_P=\beta$ and throughout $Z_P\le3$. Thus
$$
         3\ge \beta \left(1+\frac{q}{24n}\right)^{\lfloor q/4\rfloor},
          \qquad q^2\ll n\log(3/\beta).
$$
Since $\beta\ge\alpha/n^{O(1)}$, this proves (2).

The support argument avoids requiring any edge of the
original deficit set to have both ends in that set.
It also avoids a dependence on the total number of names.
The logarithm in (1) comes from the density and the
coloring in the first step.

## A general density principle

In the growth argument, all that is needed on a nonempty
part $B$ of cube measure $\beta$ is an assignment of at most
$L$ marks per vertex, and the following rule. On deleting
any $t\le a/4$ axes project the vertices avoiding those axes
in their marks. Give each occupied projected vertex an
identifier and an integer rank between one and $k$. Assume

* each identifier class on the projected cube has diameter
  at most $n-a$,
* for each occupied vertex one can retain at most $l$ of
  its preimages such that, on deleting another axis free of
  all their marks, the rank cannot decrease and equality
  preserves the identifier.

Here $1\le a\le n$. Then
$$
               a\ll k l L+\sqrt{k n\log(2k/\beta)} .           \tag{9}
$$
Indeed (6) works with $2k+2$ in place of eight and (7)
with $l$ in place of three and $a$ in place of $q-3$.
For $a$ larger than a sufficiently large multiple of $klL$
the mean rank grows by a factor at least $1+c a/(kn)$
for an absolute $c>0$. Iterate for $\lfloor a/4\rfloor$
deletions, or use the stated bound directly when $a<4$.
This proves (9).
