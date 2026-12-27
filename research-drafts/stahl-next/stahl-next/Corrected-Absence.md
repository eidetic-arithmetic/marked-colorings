# Paying for two-step appearances with overlapping gain lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Local setting](Defect-Fans.md#the-alternatives) ·
[The original absent sets](Edge-Deficit.md#propagating-the-whole-set-of-absent-names) ·
[The component tree](Local-Deficit.md#the-component-tree)

## The obstruction

Suppose that $W+3$ names suffice on $KG(2n,n-1)$ for demands
$1+e(C)$, with nonnegative integral weights of sum $W$. Equalize
the weights to $s$ with stars and take any complementary monotone
extension $P$. Suppose its Hamming distances on the middle layer
satisfy
$$
             D(X,Y)\ge 2s d(X,Y)-1\qquad(d(X,Y)\le2).             \tag{1}
$$
Use the [offset calculation](Defect-Fans.md#the-offsets).
High and low vertices have $sn+2$ and $sn+1$ names respectively.
A defect is an edge of length $2s-1$. Every defect joins a high
vertex to a low one. For a high $X$ call $X-a+b$ the entry in
row $a$, column $b$. Say a column has a defect when the step to
an entry is a defect.

**There is a high vertex with two defects in one column, or the
following configuration occurs.** There are a high vertex $X$,
an $i\in X$, three different points $j,k,b$ outside it and a
name $c$. Put $A=X-i$.

* $A+b$ is high, $A+j,A+k$ are low and $X,A+j$ is a defect.
* For **every** $a\in A$, the vertices $X-a+j,X-a+k$ are
  respectively high and low, joined by a defect. Also
  $A-a+j+k$ is high and has $c$.
* The name $c$ occurs nowhere in the closed neighborhood
  of **any high extension of $A$**. In fact
  $c\notin P(A+h+t)$ for every high extension $A+h$ and
  every $t$ outside it.

In particular when defects form a matching, at least $n$
defects use a **single point** $j$. There are $n-1$ parallel
defects exchanging $j,k$ and one exchanging $i,j$.

## How a repeated gain pays for a name

Assume from now on that no high vertex has two defects in one
column. Dually no low vertex has two defects with the same
departure. At any high vertex $X$ the defects are confined to
at most one row, since disjoint exchanges cannot both be defects
by (1). Call a row regular if no defect from $X$ occurs there.
There are at least $n-1$ such rows, with $n\ge7$ by
[strict localization](Strict-Half.md).

For every arrival $j$ the gain list
$G_j=P(X+j)\setminus P(X)$ has size $s$. Indeed this is its
capacity and every nondefective step adding $j$ uses $s$ gains.
At a regular row $a$ the losses are subsets of
$P(X)\setminus P(X-a)$ of size $s$ at high entries and
$s+1$ at low entries. The latter exhaust the list.

Suppose $G_j,G_k$ overlap. In one regular row the two entries
cannot both be low, since their losses would coincide and the
gains differ in at most $2s-2$ names. Nor can both be high.
A high in column $j$ and a high in column $k$ in **different**
rows would have distance at most $4s-2$, contradicting (1).
Two high entries in one regular row would thus force two lows
in any other regular row. Consequently in all regular rows $a$
we have after ordering the columns
$$
                  Z_a=X-a+j\text{ high},\qquad
                  Y_a=X-a+k\text{ low}.
$$
Their losses differ in one name and their gains differ in at
most $2s-2$. Equality is necessary. The overlap is a singleton
and $Z_aY_a$ is a defect. No three gain lists intersect, since
all three pairs would need opposite types at a regular row.

The union $P(Z_a)\cup P(Y_a)$ leaves room for one further
name in $P(Z_a+k)$. There is exactly one, say $c_a$, by the
full size of the gain list at $Z_a$. The step from $Z_a$ adding
$k$ and removing any $u\in X-a$ is nondefective, since $Z_aY_a$
is already a defect adding $k$. Thus
$$
                     c_a\in P(X-a-u+j+k).                        \tag{2}
$$
Write $L_a$ for the $s$ losses from $X$ to $Z_a$.

For distinct regular $a,u$, the gain list at $Z_u$ on adding
$k$ consists of $G_k\setminus G_j$ and $c_u$. The same holds
at $Z_a$. The losses $L_a,L_u$ are disjoint, since $Z_a,Z_u$
have identical gains from $X$ and distance $2s$. Thus if
$c_a$ is outside $P(X)$, (2) forces $c_u=c_a$, since $c_a$
lies outside $G_j\cup G_k$. The other possibility is that
every $c_a$ belongs to $L_a$.

## One comparison for an entire row

Let $U(X)$ be the union of $P(X+t)$ over all arrivals $t$.
Adjoin to it all $c_a$ above, for every overlapping pair and
every regular row, giving $U^*(X)$. For each overlap this adds
at most one name. Since the overlaps are singletons and none
is triple,
$$
                    |U^*(X)|\le sn+2+ns=2sn+2 .
$$
There is at least one name left out. All names left out are
absent on the entire closed neighborhood of $X$.

For a lower set $A=X-i$ let
$$
 B(A)=\bigcup_{\substack{A+h\ \mathrm{high}\\t\notin A+h}}P(A+h+t).
$$
Then
$$
                  U(X)\subseteq B(A)\subseteq U^*(X),             \tag{3}
$$
with equality on the right for every regular row $i$.
Indeed consider the upper palette on $A+h+t$ with $h,t\ne i$
and $A+h$ high. It is exhausted by the two middle palettes
unless the edge between $A+h,A+t$ is defective, by their
sizes and distances. In the latter case $A+t$ is low, so its
step to $X$ cannot be defective as well. It would have the
same departure $t$. Thus these two entries were nondefective
from $X$. Their losses differ by one and their gains must
overlap in one name.
The orientation agrees with the regular rows by
the disjoint high-step test. Even if $i$ is irregular, (2)
still holds at $i$ for this pair. The same two-row comparison
with any regular row shows that the extra name is either in
$P(X)$ or among the names already adjoined. This proves (3).
For regular $i$, all overlaps contribute in this very row, so
every adjoined name outside $P(X)$ belongs to $B(A)$.

Suppose equality on the right held for every $A$ with at
least two high extensions, at every such extension. Then
$U^*$ would be constant on high components. Their nonempty
sets of omitted names would be absent throughout their closed
neighborhoods. By complementation the same names would be
present throughout the closed neighborhoods of the complementary
low components. This contradicts the adjacency of two such
components supplied by the [tree](Local-Deficit.md#the-component-tree).

## The row where equality fails

Take $X,A=X-i$ with another high extension $A+b$ and
$c\in U^*(X)\setminus B(A)$. Row $i$ is irregular. Choose the
overlap $j,k$ supplying $c$. All rows $a\ne i$ are regular
and all their extra names for this pair are $c$. In particular
(2) puts $c$ on $A-a+j+k$ for every $a\in A$. Thus $A+j,A+k$
are both low, or their common upper palette would put $c$
in $B(A)$. This also gives $b\ne j,k$.

The edge to $A+j$ must be a defect. Otherwise it is full,
and the one to $A+k$ must be defective since two full
steps here are impossible. For $a\ne i$ the losses on the
full steps to $A+j$ and $Y_a$ are disjoint. They already
share a gain and (1) permits only one common change. The
losses to $A+k$ are a subset of those to $A+j$, so are
also disjoint from the losses to $Y_a$. But $A+k$ and $Y_a$
would then differ on $2s+1$ losses and one gain, impossible.

Finally $A-a+j+k$ must be high. If it were low, look at
its complement as a high center. Two entries of a single
row are the complements of $Z_a,Y_a$, joined by a defect.
As in the proof of (3), they give an overlap. In a different
row, replacing the returning point $i$ by $a$ in the
uncomplemented picture, the entries are the complements of
$A+j,A+k$. Both are high. This contradicts the disjoint
high-step test with any regular row of the new center having
a distinct departure. This completes the proof.
