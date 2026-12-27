# Erasing centers until three marks remain

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass saving for $1+e(S)$ on five-sets at
$n\ge16$ with $6\le z\le14$ positive points, **at most
$z-4$ unit marks can center Hilton–Milner classes**.
The other weights are arbitrary. The point of the argument
is that the exceptions still requiring payment after the
erasures fall into disjoint groups of at least three centers.

## Which blocks leave a loss

Take $z-3$ such unit centers, one maximal class $H_x$ at
each, and write $T$ for the three remaining marks. Each
$H_x$ has one exceptional five-set $E_x$ among the positive
points and block $B_x=E_x+x$. At every chosen center
$y\in E_x$ we have identical full palettes
$$
                     P(E_x)=P(E_x-y+x)
$$
by [repair](repair.md#one-exception). Hence if $H_y$ serves
$E_x$, it serves $E_x-y+x$, which must be $E_y$. This
requires $B_y=B_x$.

The exceptions are distinct. If $E_x=E_w$ for $w\ne x$,
exchanging a chosen $y\in E_x$ for $x$ would lose $H_w$.
Such a $y$ exists since just three positive points are
outside the chosen centers.

Erase all the chosen units and classes. On $E_x$, if any
chosen $y\in E_x$ has a different block, its removed unit
pays for the exception at $x$ since $H_y$ missed this site.
Every other through-center deletion is paid by its own unit.
Thus only blocks containing **no chosen center of any
different block** can leave losses. In each such block
$B=S\cup J$ we have $J\subseteq T$ and $S$ is the group of
centers with that block. The groups $S$ are disjoint,
$3\le |S|\le6$, and their total size is at most eleven.
The losses are at most one at each $B-x$ for $x\in S$.

## A price with losses inside disjoint groups

Take $m\ge13$ ordinary points and three marks $T$ with
nonnegative integer weights of total $W$. Take disjoint
ordinary groups $S$ of sizes three through six, of total
size at most eleven, and for each choose $J\subseteq T$ of
size $6-|S|$. Allow one loss at each $(S-x)\cup J$,
$x\in S$. The price is still **$m-5+W$**. This proves the
result on taking $m=n-3$ after the erasures above.

Suppose $p+2+W$ names suffice where $p=m-8$. Omit the
damaged ordinary sites and choose one name per other
ordinary site. From here on write $P(A)$ for the chosen
ordinary names used off $A$, with $O=P(\varnothing)$.
All ordinary omissions are inside one six-set if present.
By the sites containing $T$,
$$
          |P(E)|\le p+1+\mathbf1_{\{E\text{ inside a group of size three}\}}
                      \qquad (|E|=2).
$$
The [small-order growth bounds](sparse-growth.md#omitting-everything-inside-six-points)
on $m-1$ points give at most $p+3$ names off any singleton,
and at most $p+2$ off singletons outside groups of size
three. Indeed the excess is respectively at most two and
zero. On the whole ground the excess is thus at most nine,
or at most three with ordinary omissions, giving
$|O|\le p+4$.

### The group signs

Use the [signed faces](three-marks.md#one-extra-symbol) of
the ordinary ground. Give each group a separate symbol.
If there are three groups, at least one is a triple. Leave
one such triple without a symbol. At $(A,B)$ permit a positive
group sign when
$$
              A\subseteq D,\quad B\cap D=\varnothing,\qquad
              D=S\quad\text{or}\quad D=S-x\ (x\in S).
$$
Permit the negative sign by reversal. Both signs are possible
only when each side has at most one point and their union
lies in $S$. Thus on a nonempty face at most one group can
have both signs. These permissions pass to subfaces.

With a side of size at least two, any group sign supplies a
cone. In the absence of such signs, the following facts hold.

* If a side has size four or three, every site on that exact
  trace with respectively one or two marks is intact.
* If disjoint sides of sizes $(3,3)$ or $(3,2)$ have equal
  ordinary lists of size $p+2$, every internal pair on each
  side lies inside a group of size three. So the triple
  occupies a whole group and the other side lies inside
  another. At least one has a symbol, a contradiction.
  A four-set cannot have $p+2$ names at all, since it has
  an internal pair outside the damaged triangles.

### Comparing the columns

Use positive names from $P(B)$ and negative ones from $P(A)$.
Introduce the [extra symbol](two-short-lists.md#comparing-the-columns)
$*$ on pairs of disjoint four-sets with equal ordinary lists
of size $p$ and no group sign. For clarity, let $V_i(X)$
be the palette on $X+i$, $K_i(D)$ the complement of the
palette on $D+(T-i)$, with intact sites trimmed to demand.
At intact comparisons with $X,D$ disjoint of sizes four and
three we have
$$
 P(D)\cup V_i(X)\subseteq K_i(D),\qquad P(X)\cap V_i(X)=\varnothing,
 \qquad |K_i(D)|-|V_i(X)|=p .
$$
In particular equal ordinary lists have size at most $p$.

Choose index 1 so that all $K_1$ are intact, possible since
there are at most two groups of size four. At disjoint
four-sets $X,Y$ with equal ordinary lists $C$ and no group
sign, comparing with any triple of $Y$ gives $|C|\le p$.
At equality $V_1(X)=K_1(D)\setminus C$ for any such triple
$D$, so keeping $Y$ fixed fixes $V_1(X)$. The same holds in
reverse. Moreover $V_1(X)\ne V_1(Y)$ as otherwise that common
column, $V_2(X)$ and $V_3(Y)$ are disjoint outside $C$,
needing $W+3$ names where only $W+2$ remain. Point $*$ to
the greater first column in any fixed total order, passing
signs to subfaces. All comparisons keeping one side fixed
give the same direction relative to that side.

At disjoint triples $A,B$ with equal ordinary lists of size
$p+1$ and no group sign, no such comparison can extend the
face. Otherwise $C$ misses one name of the common list and
all $K_i(A),K_i(B)$ are intact. The displayed inclusions
force this name in every column on both four-sets, impossible.

### Filling the cells

Use [subdivision](ordinary-holes.md#a-separate-symbol-for-a-missing-site)
on faces having a retained ordinary site on at least one
side. If a side has size at least five but contains no retained
site it is a five- or six-subset of the group of size six.
Its group sign supplies a cone. On the remaining faces use
cones whenever the unsigned lists differ. When they agree
we need common size less than $m-s$ at total size $s$,
so the prescribed boundary vanishes by dimension.

* At $s=8,7$ the common ordinary size is at most $p$.
  At size eight equality supplies a single direction of $*$,
  and a smaller ordinary list allows neither direction.
  At size seven the fixed four-set allows at most one
  direction.
* At $s=6$ the ordinary size is at most $p+1$. At equality
  the triple comparison or the fixed four-set excludes
  both signs occurring together. At $s=5$ again the size is
  at most $p+1$, so even with $*$ we have at most $p+2$.
* At $s=4,3$ at least one side has size two or more, so we
  have at most $p+2$ ordinary names and $*$ in common.
  At $s=2,1$ use at most $p+3$ ordinary names, $*$ and at
  most one group symbol, still fewer than $m-s$.

In all there are at most $p+4+1+2=m-1$ symbols. The
[alternating count](rainbow-pairs.md#counting-interlacing-pairs)
is impossible. The ordinary coloring with stars gives the
upper bound.
