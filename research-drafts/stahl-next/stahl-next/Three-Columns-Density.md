# Three arbitrary weights at order $O(k^2/\log k)$

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every sufficiently large $k$ and every
$$
                    n\ge k+\frac{1000 k^2}{\log k},
$$
the price of demand $1+e(S)$ on the $k$-sets of $n$ points
is exactly $n-2k+2+W$ for nonnegative integer weights of
arbitrary total $W$ on at most three points. Here $\log$ is
natural. Disjoint sites require disjoint palettes.

The point of the logarithm is that we can protect many names
at once even when a typical point belongs to order $\log k$
of their witnesses. We use two kinds of witnesses for a
proper coloring of the ordinary $k$-sets. A name occurring
densely on some $3k$ points survives random deletions except
for a short list of individual points and a probability of
second order. The names that do not admit this argument will
be few by Schrijver's theorem on the **$3k$-sets**. We protect
those names by a single site each, using the fact that the
anchor cannot be deleted.

## A random deletion estimate

Let $H$ have $3k$ points. Suppose a family of $k$-sets in
$H$ has density at least $1/r$, where $r\ge1$. Delete each
point of an arbitrary subset of $H$ independently with
probability $q$, leaving all other points. Let $L=\log(2er)$.
For $qL$ sufficiently small the probability that no member
survives is $O(qL)$. There is a fixed set $D\subseteq H$ of
$O(L)$ points such that the probability of this failure
**and deleting no point of $D$** is $O(q^2L^2)$. All constants
are absolute, and the set $D$ depends only on the family.

Here is a proof of both estimates. Let $f(T)$ indicate that
some member survives deletion of $T$. Under uniform $T\subseteq H$
its mean $\rho$ is at least $1/(2r)$. Indeed with probability
at least half, at least $k$ points remain, and a random
$k$-subset of them is uniform. Use the Walsh expansion of
$g=f/\rho$ in characters $\prod_{i\in S}(1-2\mathbf 1_{i\in T})$,
with coefficients $a_S$. Put $j=\lceil L\rceil$. Then
$$
                  \sum_S(2j-1)^{-|S|}a_S^2\le e.             \tag{1}
$$
For completeness the operator multiplying the coefficient
at $S$ by $(2j-1)^{-|S|/2}$ sends $L^2$ to $L^{2j}$ with
norm at most one. For a single sign $\epsilon$ use
$$
        \mathbb E_\epsilon (u+\epsilon v)^{2j}
                    \le (u^2+(2j-1)v^2)^j ,
$$
by $\binom{2j}{2i}\le\binom ji(2j-1)^i$. Induct on the
coordinates using the triangle inequality in $L^j$ on the
two squares. Duality gives (1) since
$\|g\|_{2j/(2j-1)}^2=\rho^{-1/j}\le e$.

Let $Y$ be the actual random deletion set, with indicators
$Y_i$ on the selected subset. Extend it to a uniform $T$
by independently adding each undeleted point of that subset
with probability $(1/2-q)/(1-q)$, and each outside point with
probability $1/2$. Then
$$
    \mathbb E[g(T)\mid Y]=
       1-\sum_i a_{\{i\}}\frac{Y_i-q}{1-q}+R ,
$$
where the sum is on the selected subset. The remainder has
second moment at most $e((2j-1)q/(1-q))^2$ by (1).
Indeed the conditional character factors on those points
are $(q-Y_i)/(1-q)$, orthogonal in products and with second
moment $q/(1-q)$, while outside factors give zero.
The first-order part has variance $O(qL)$ by the same estimate.
When deletion of $Y$ kills the family this conditional
expectation is zero by monotonicity. This proves the first bound.

Write $a_i=a_{\{i\}}\in[0,1]$ by monotonicity and normalization.
Take $D$ to be all points with $a_i>1/8$.
Equation (1) gives $\sum a_i^2=O(L)$, hence $|D|=O(L)$.
If $Y$ avoids $D$, the sum of $a_i(Y_i-q)$ over $D$ is
nonpositive. Except with probability $O(q^2L^2)$ we have
$|R|<1/2$. Thus failure in this case needs
$\sum_{i\notin D}a_i(Y_i-q)\ge1/3$ for small $q$. For
$\lambda=8\log(1/(qL))$ the exponential moment of this
last sum at $\lambda$ is at most
$$
  \exp\left(q\sum_{i\notin D}(e^{\lambda a_i}-1-\lambda a_i)\right)
    \le \exp\left(64q e^{\lambda/8}\sum_i a_i^2\right)=O(1).
$$
The inequality follows by the power series on $[0,1/8]$.
The upper tail is $O((qL)^{8/3})$, giving the second bound.
At $q=0$ both claims are immediate.

## Simultaneously protecting names on anchored sites

Suppose a proper coloring of the $k$-sets of $N$ points uses
$$
       r=N-2k+2+s,\qquad 0\le s\le4k,\qquad
       N\ge 1000 k^2/\log k .
$$
Fix $A$ of size $k-R$ and let $C$ be the names seen on sites
containing $A$. For any $1\le t\le R\le k$ we can delete
$t$ points **outside $A$** losing at most
$$
                         R/4+5t/4                              \tag{2}
$$
of the names of $C$ from the coloring. Survival here only
requires an ordinary witness avoiding the deletion. It need
not contain $A$.

For a name $c$ call a $3k$-set dense for $c$ if at least a
$1/r$ fraction of its sites have name $c$. Let $I_c$ be the
intersection of all these dense sets, taking the entire ground
when there are none. Greedily take disjoint pairs outside $A$,
each contained in $I_c$ for a distinct $c\in C$, until no
further pair is available. Call the selected names reserved.
There are at most $s+4k\le8k$ reserved names. Indeed put
the pairs consecutively on a cycle. Color each stable $3k$-set
by any name dense on it. Some name always qualifies, and this
coloring is proper because the original one is. No reserved
name occurs. Schrijver's theorem requires at least $N-6k+2$
remaining names, proving the bound.

Let $U$ be the points outside $A$ and all the pairs. For
each unreserved $c\in C$ at most one point of $I_c$ remains
in $U$. Call it the center if present. If $Y$ deletes points
independently with probability $q$ in any fixed subset of $U$,
then
$$
   \Pr(c\text{ lost on deleting }Y\setminus I_c)
                         =O(q^2L^2),\qquad L=\log(2er).          \tag{3}
$$
Indeed fix one dense set for $c$, which exists since
$|U|\ge N-17k>1$. Apply the random deletion estimate to get
its $D$, using the sampling subset with $I_c$ removed.
If $Y\setminus I_c$ avoids $D$ the claim follows there. For
every $x\in D\cap U$ other than the possible center, there is a
dense set for $c$ avoiding $x$. Loss on this set has probability
$O(qL)$ independently of deleting $x$. Summing over the $O(L)$
points proves (3).

We next choose the subset of $U$ in which to sample. Since
there are at most $r$ centers counted with multiplicity, at
least $N/3$ points of $U$ carry at most one. For every reserved
name fix a witness containing $A$. There are at most $8kR$
incidences between these witnesses and $U$. Thus at least
$N/6$ of the points with at most one center lie in at most
$48kR/N$ such witnesses.

Allow the loss of $\lfloor R/4\rfloor$ uniformly chosen
reserved names, or all if fewer. Keep a point of this last
group if every reserved witness through it belongs to an
allowed name. The probability of keeping each point is at least
$$
        \left(\frac R{64k}\right)^{48kR/N}
           \ge \exp\left(-48(\log 64)k^2/N\right)
           \ge k^{-1/5}.
$$
For the first inequality, if the incidence count is positive
it is at most $R/16$ for large $k$, so the successive required
choices each have conditional probability at least $R/(64k)$.
For the second use $R\log(64k/R)\le k\log64$.
Fix an outcome with a pool of size $M\ge N/(6k^{1/5})$.

Sample from the pool with $q=2t/M$. Now $qL=o(1)$ and the
expected number of losses in (3), summed over all names, is
$$
        O(Nq^2L^2)=O(t^2 k^{2/5}(\log N)^2/N)=o(t)
$$
uniformly in the stated range. With probability at least
$1/6$ we have $|Y|\ge t$ by the second moment bound
$\mathbb E|Y|^2\le4t^2+2t$ and Cauchy–Schwarz.
We may therefore take such a sample with at most $t/4$
losses in (3), and shrink it to exactly $t$ points. Every
unreserved name lost in the smaller deletion is either among
those losses or has a center in the smaller deletion. The
latter cost at most $t$ since each selected point carries at
most one center. All but at most $R/4$ reserved names retain
their chosen witnesses, proving (2).

## From simultaneous deletion to the price

Suppose a saving to $n-2k+1+W$ names exists. Choose one name
per ordinary $k$-set off the three marks, allowing marks of
zero weight. As usual put $m=n-3$ and $p=m-2k+2$.
Every $N_0=n-k$ ordinary points see at most $p+1=n-2k$
names, by the demand at the complementary site containing
all three marks.

For $N_t=N_0+t$ with $0\le t\le k-3$ write
$N_t-2k+2+s_t$ for the largest number of ordinary names on
$N_t$ points. We claim $s_t\le2k$ throughout. Initially
$s_0\le k-2$. At a maximizing set of $N=N_t$ points with
$t\ge1$, let $h$ be the minimum loss from deleting a point.
Then
$$
        s_t\le s_{t-1}+h-1,\qquad Nh\le k(N-2k+2+s_t),
$$
the second inequality by one witness per name. Thus under
the induction hypothesis $h(N-k)\le k(N+1)$, giving
$h\le2k$ and $s_t\le4k$ for large $k$. Apply (2) with
$R=k$, so the list is the whole palette on this restriction.
After the $t$ deletions at most $N_0-2k+2+s_0$ names remain.
Consequently
$$
            s_t\le s_0+k/4+t/4\le 3k/2-2.
$$
This proves the claim, and also gives this sharper bound
at the last step.

Consider a deep face $(A,B)$ in the
[anchored criterion](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
Exchange the sides to suppose $a\ge b$, with
$a=k-1-|A|$ and $b=k-1-|B|$. The ordinary ground off $B$
has size $N_t$ for $t=b-2$. Apply (2) there with $R=a+1$
and anchor $A$, using $s\le s_t$. The first anchored list
has size at most
$$
        p+1+R/4+5t/4 < p+a+b+1,
$$
since the deletion leaves $N_0$ points and $a+b=R+t+1$
with $t\le R$. Thus the exceptional equality is impossible
on every deep face. The criterion with $h=k-1$ forces
at least $m+1$ ordinary names, contradicting the last bound
on $s_{k-3}$. The ordinary Kneser coloring and one star per
weight unit give the matching upper bound.
