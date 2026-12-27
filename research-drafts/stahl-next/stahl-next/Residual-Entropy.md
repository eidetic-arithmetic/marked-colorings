# The first four-unit interval leaves nearly a first three-unit interval outside it

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two thresholds](Opposite-Slices.md) · [Endpoint lists](Three-Residual-Colors.md#the-lists-and-four-remaining-names)

## Result

For every saving in the [actual marked setting](Opposite-Slices.md#two-distances)
and every monotone complementary extension, the first distances
$r,q$ with excess at least three and four satisfy
$$
                       q+r<n+4\sqrt q .                       \tag{1}
$$
Equivalently some pair with negative excess has distance
greater than $r-4\sqrt q$. The estimate is uniform in the
weights and in the resulting number of names. It matters for
long four-unit intervals, including $q$ much larger than $2r$.

Write $m=n-q$, $h=r-m$. Suppose $h\ge4\sqrt q$. Since $m<r$,
[the two-threshold bound](Opposite-Slices.md#two-distances)
gives $q\ge 2r-1$. Thus $h\le(q-1)/2$ and $q>64$.
We use $E\ge0$ on all distances greater than $m$ by
complementation. We will not assume a bound on the offsets
at individual vertices.

## A matched cube and its possible errors

Take $X=IK$, $Y=JK$ at distance $q$ with excess four.
Use the [four remaining names](Three-Residual-Colors.md#the-lists-and-four-remaining-names)
$L,P_0,R,Q_0$, the natural lists $A_i,B_j$ of size $s$, and
the endpoint arrays $S_{ij},T_{ij}$ there. These conclusions
need only $m<r$ and minimality of $q$: all common lists
are full, so the [full-list comparison](Signed-Intervals.md#one-full-list-centers-both-endpoints)
puts both endpoint offsets in $\{0,1\}$. Explicitly, two
first vertices in a single column differ on two full lists
of size $s$, so their two capacities force their offset
into this range. A full step replaces an offset $z$ by $1-z$,
giving the assertion at $X$ and similarly at $Y$. The two
endpoint offsets agree and we take them both to be one.

Match $I$ to $J$. The cube $\{0,1\}^q$ indicates which
matched exchanges to make from $X$. Denote a resulting vertex
by $W$, the number of exchanges by $p$ and the set present
among the four remaining names by $H(W)$. Two kinds of errors
are counted:

* a list name whose presence disagrees with membership of
  its point in $W$,
* a name outside $U=P(X)\triangle P(Y)$ disagreeing with
  its common endpoint value.

Call an offset ordinary when it is zero or one. On the band
$$
                   b\le p\le q-b,\qquad b=\max(2,m),
$$
there are **at most two errors**, and at most one at ordinary
offsets. We give the details.

Set $e=E(X,W)$, $f=E(Y,W)$. Both are at most three and their
sum is four plus twice the number of errors outside $U$.
Write $F=P(X)\triangle P(W)$. An index is selected when its
exchange was made. For selected $i,j$ (not necessarily matched
to one another) compare to $X-i+j$ at distance $p-1$:
$$
                     e-1+2|S_{ij}\setminus F|\le3 .            \tag{2}
$$
For unselected $i,j$ the distance to $X-i+j$ is $p+1>m$,
giving
$$
                     e+1-2|S_{ij}\cap F|\ge0 .                 \tag{3}
$$
The same tests apply from $Y$ interchanging selected with
unselected and using $T_{ij}$.

If $e=f=3$, (2) from both sides makes all lists correct.
Only the single outside error remains. Otherwise there is no
outside error and $e+f=4$. If $e=1$, the reverse of (2) shows
that all unselected lists are correct and $R$ is absent.
If $e=2$, then either $L$ stays present, so every selected
list is correct by (2), or $L$ is lost and every unselected
list is correct by (3). In case $e=3,f=1$ interchange the
endpoints.

Thus for the remaining verification we may always orient so that
all errors are on selected lists and $e\in\{1,2\}$. Write $x$
for their number. Then
$$
                     e=|H(W)\triangle\{L,P_0\}|-x.
$$
For $e=1$ the first term is at most three since $R$ is absent,
and for $e=2$ it is at most four. Thus $x\le2$. If $x=2$
then $L,P_0$ are both lost and $Q_0$ gained, with $R$ gained
exactly for $e=2$. By (2) no selected $A_i$ and selected $B_j$
can both have errors, so the two are either two surpluses or
two omissions. With the lists corrected, $W$ would have
offset $e-1$. Two surpluses or two omissions put the actual
offset outside $\{0,1\}$, proving the assertions.

## Few directions can change a single error

At each band vertex mark the directions whose moving lists
have errors there. There are at most two such directions.
Call an edge within the band paid if marked at either end.

On every unpaid edge the moving lists spend all $2s$ changes
and include $s$ gains and $s$ losses. Thus both endpoints
have ordinary offset by the capacities. If both bear a single
error, the erroneous name must be identical: two different
errors outside the moving lists would cost two further changes.

Call a band vertex regular when it has ordinary offset and
exactly one error. At regular vertices only, assign a tag
equal to the erroneous name. For any two vertices with
identical tag and identical $H$, the distance of the palettes
is exactly $2sd$. Indeed the identical errors flip the same
bit on both sides. This also holds for any two vertices
without errors and with the same $H$. Consequently each
of these classes has cube diameter at most $q-h$, since
$d>q-h=n-r$ would imply $E\ge1$.

## A cutoff around the ordinary vertices without errors

Use uniform probability on the cube. A class $A$ of diameter
at most $q-h$ has measure at most $\exp(-h^2/(2q))$.
More generally its radius-$t$ neighborhood for $2t<h$ has
measure at most
$$
                         \exp(-(h-2t)^2/(2q)).
$$
Indeed $d(x,A)-d(x,-A)$ has mean zero by the cube antipode,
changes by at most two per bit and is at most $2t-h$ on
that neighborhood. Apply the bounded differences inequality.
Here $-A$ denotes the cube antipode, with $K$ still fixed.

Let $B$ consist of the complement of the band together with
the ordinary band vertices without errors. The latter have
$|H|=1$ or $2$ since their lists are correct and the other
names have their common endpoint values. Thus ten classes
suffice. With $t=\sqrt q/2$ put
$$
                      w(x)=\min(1,d(x,B)/t).
$$
The measure where $w<1$ is less than $0.112$. Indeed the
ten classes cost at most $10\exp(-9/2)$, and the two tails
at most $2\exp(-18)$ by the binomial tail bound since
$q/2-b+1-t\ge3\sqrt q$.

Among vertices where $w=1$, the probability mass of vertices
with nonordinary offset is at most $4/q$. Each has all $q$
neighbors in the band and all incident edges paid. Count
oriented paid edges: at most two outgoing marks per vertex
give at most four oriented paid edges per vertex on average.
Consequently
$$
           \mathbb E[w^2\mathbf1_{\rm regular}]
                     \ge 1-0.112-4/q>0.82 .                    \tag{4}
$$

## Entropy of the erroneous name

For each name $a$ put $g_a=w$ on its tag class and zero elsewhere.
The probability of that class is at most $16\exp(-h^2/(2q))$
by splitting according to $H$. With natural logarithms the
entropy of $g_a^2$ is therefore at least
$$
       \operatorname{Ent}(g_a^2)\ge
          (h^2/(2q)-\log 16)\mathbb E[g_a^2]
$$
by Jensen on the support. By (4) their sum is greater than
$0.82(8-\log16)>4$.

On the other hand the cube log-Sobolev inequality gives
$$
     \sum_a\operatorname{Ent}(g_a^2)
        \le \tfrac12\mathbb E\sum_{i,a}(g_a(x)-g_a(x^i))^2,
$$
where $x^i$ toggles direction $i$. This normalization follows
by entropy tensorization from the two-point bound
$\operatorname{Ent}(g^2)\le(g(0)-g(1))^2/2$ for nonnegative $g$.
For instance, normalize the two squares to $1\pm u$.
The derivatives of the two sides for $0\le u<1$ are
$\operatorname{arctanh}u$ and $u/\sqrt{1-u^2}$ respectively,
ordered by another differentiation.

Each edge contributes at most $(w(x)-w(x^i))^2$ to the inner
sum over $a$, plus an extra amount in the following cases.
For two regular vertices of different tags, the extra is at
most two. For one regular and one nonordinary band vertex,
it is at most one. All these edges are paid. A nonregular
vertex of any other kind has $w=0$, requiring no extra charge.
Charge each extra to one end marking that edge. A regular end
marks at most one direction, and a nonordinary end at most two
but at cost at most one each. An ordinary vertex without errors
marks none. Thus the extra charges after the factor $1/2$
are at most two in expectation. The cutoff costs at most
$q/(2t^2)=2$. This gives the opposite bound of four, proving (1).
