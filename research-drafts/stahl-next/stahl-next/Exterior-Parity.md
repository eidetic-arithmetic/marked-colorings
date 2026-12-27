# A deficit of two forces a wide gap between the first excess thresholds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[First excess](First-Excess.md) · [Two thresholds](Opposite-Slices.md) ·
[The next boundary](Double-Boundary.md)

## A parity test on a single product of Johnson graphs

Take $2sn+3$ binary labels on the $n$-sets of $2n$ points,
opposite at complements and at Hamming distance $D\le 2s+1$
on each exchange. Write $E=D-2sd$ at Johnson distance $d$.
Let $r$ be the first distance with $E\ge3$, and $q$ the first
with $E\ge4$ (or $+\infty$ if there is none).

For a pair $X,Y$ at distance $m$ with $E(X,Y)\le-2$ there is
**no** integer $p$ satisfying all three conditions
$$
  0\le p<r,\qquad 2p\le n-m<q+p,\qquad n-2p<r.                 \tag{1}
$$
In particular if
$$
                        n\le 3r-3,\qquad q>n-r,               \tag{2}
$$
then
$$
                   -1\le E(X,Y)\le4\quad\text{on every pair}.
$$

Indeed make $p$ exchanges from $X$ removing points from
$X\cap Y$ and adding points outside $X\cup Y$. Each of the
two available pools has size $n-m$. Every resulting vertex
$Z$ satisfies
$$
    0\le E(Y,Z)\le E(Y,X)+E(X,Z)\le-2+2=0.
$$
The lower bound uses $d(Y,Z^c)=n-m-p<q$ and
$E(Y,Z)=3-E(Y,Z^c)$. Thus **every** $D(X,Z)$ has the same
parity. All edges among these vertices cost at most $2s$,
by parity of Hamming distance.

Choose two such vertices using disjoint removals and disjoint
additions. Their distance is $2p$ even within the product:
replace the removed points one at a time, then the added
points one at a time. Their excess is therefore nonpositive.
Complementing one vertex gives excess at least three at
distance $n-2p<r$, a contradiction.

For the consequence under (2), a deficit of two forces
$m\le n-q-1$ by extending the pair one exchange, since the
extended pair still has negative excess. Thus $1\le m\le r-2$.
Take $p=\min(r-1,\lfloor(n-m)/2\rfloor)$. When $p=r-1$
we have $n-m-p\le n-r<q$ and $n-2p\le r-1$. Otherwise
$n-m-p\le r-1<q$ and $n-2p\le m+1<r$. This verifies (1).
The opposite bound follows by complementation.

## All changed labels on the first negative interval

In the [actual saving](Opposite-Slices.md#two-distances) with
$n=2r+2$ and $r\ge5$, the [next boundary](Double-Boundary.md#the-first-gap-at-the-next-boundary)
gives $q\ge n-3$. Thus (2) holds. Every negative excess equals
$-1$, and it occurs only at distances at most three. In
particular the [defect configuration](Defect-Fans.md#the-alternatives)
is forced. Let $m=n-q$ be the largest distance with negative
excess.

More generally every pair $X,Y$ with $E(X,Y)=-1$ under (2)
retains all its differing readings on the respective sides
when making any common $p$ exchanges as above with
$$
               n-m-q<p<r .
$$
Indeed $E(Y,Z)\ge0$ and $E(X,Z)\le2$ as in the proof. A common
change on $YX$ and $XZ$ would reduce the sum by at least two,
giving negative excess on $YZ$. This applies equally from $Y$.
Complementing the two resulting vertices also gives the claim
whenever $n-m-p$ lies in the displayed range. In particular for
$m=n-q\le3$ at $n=2r+2$, all $p$ are covered when $m=3$,
and only the middle rank $p=r$ can be missing when $m=2$.
The endpoint cases $p=0,n-m$ follow directly by oppositeness.
