# A saving forces a deficit on a single exchange

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Local alternatives and component tree](Local-Deficit.md) · [Strict localization](Strict-Half.md)

## Result

In the [marked setting](Local-Deficit.md#the-local-obstruction)
some exchange $X\to X-i+j$ has distance at most $2s-1$
after equalization. Before adding the point stars the distance
is at most $e_i+e_j-1$.

Assume all distances on exchanges are at least $2s$. Use the
same notation, including the lists $D_i,G_j$ at $X$. We may
take $n\ge7$ by [strict localization](Strict-Half.md), since
the shortest interval with at least three units of excess
has length at least three and strictly less than $n/2$.

## Eliminating offset two without a distance-two bound

As in [the offset test](Local-Deficit.md#only-two-offsets),
neighboring offsets have sum in $\{0,1,2\}$. Any offset
at least two is exactly two and has only offset-zero
neighbors. Suppose $z(X)=2$, and write
$Y_{ij}=X-i+j$. At $Y_{ij}$ the complete set $G_j$ of
$s-1$ names has been gained from $X$, and a subset $B_{ij}$
of $s+1$ names has been lost from $D_i$, of size at most $s+2$.

For $j\ne k$ compare $Y_{ij}$ and $Y_{ik}$. Their even
distance is $2s$, while the losses differ on at most two
names and the gains on at most $2s-2$. Hence all $G_j$ are
disjoint and $B_{ij}=D_i\setminus\{c_{ij}\}$, with the
$c_{ij}$ distinct for fixed $i$.

Fix distinct $i,l$. For each $j$ comparing $Y_{ij}$ with
$Y_{lj}$ gives $|B_{ij}\cap B_{lj}|=1$. Thus
$|D_i\cap D_l|\le3$. Since $n\ge7$ some column omits
nothing from this intersection on either row. Consequently
$|D_i\cap D_l|=1$ and no omission $c_{ij}$ belongs to
another $D_l$.

Now consider
$$
                  Z_{jk}=X-i-l+j+k\qquad(j\ne k).
$$
At $Y_{ij}$ the loss capacity for departure $l$ is $s$.
It is used completely on the step to $Y_{lj}$, where the
loss is $B_{lj}\setminus B_{ij}$. Thus the step from $Y_{ij}$
to $Z_{jk}$ loses only names from this same set. In particular
$Z_{jk}$ retains $G_j$ and $c_{ij}$. Using all four choices
of one departure and one arrival, we see that $P(Z_{jk})$
contains the disjoint union
$$
   \big(P(X)\setminus(D_i\cup D_l)\big)
       \ \sqcup\ G_j\ \sqcup\ G_k\ \sqcup\
               \{c_{ij},c_{lj},c_{ik},c_{lk}\}.                 \tag{1}
$$
Its size is $sn+3-(2s+3)+2(s-1)+4=sn+2$.
Thus all $Z_{jk}$ have offset at least one. Each has a
neighbor among the others, so all have offset exactly one.
This forces equality in (1). Varying $k$ with $j$ fixed
now loses $s+1$ names and gains $s+1$, impossible on an
exchange.

## Propagating the whole set of absent names

By complementation every offset is now zero or one.
At a high vertex $X$ (offset one), each exchange uses the
entire gain list $G_j$ of size $s$, whether its other end
is high or low. The set $M(X)$ of names absent throughout
the closed neighborhood of $X$ is nonempty. Indeed $sn+1$
names are absent at $X$, and at most $sn$ of them are in
the union of the gain lists.

For adjacent high vertices $X,Y=X-i+j$, every gain list
at $Y$ is used on a step back to $X$ or to a common neighbor
$X-i+k$. Therefore $M(X)\subseteq M(Y)$ and by symmetry
$M(X)=M(Y)$. This argument requires no disjointness of
gain lists. By complementation the low vertices have
nonempty sets of names present throughout their closed
neighborhoods, constant on each low component. The
[component tree](Local-Deficit.md#the-component-tree)
has adjacent complementary components. Their two sets
are equal by complementation, but every name in one
must be absent and in the other present at the same
vertex. This contradiction proves the result.
