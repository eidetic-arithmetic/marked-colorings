# How much can a shared neighborhood charge?

Let $a,b$ be distinct nonadjacent vertices and $K$ the graph induced on their common neighbors. There is a sharp upper envelope for **every pair of prescribed lists** if a proper coloring in which $a,b$ agree is known. There is also a fractional bound with no such hypothesis.

## The extremal graph at all integral folds

Fix a proper $(r+1)$-coloring using one distinguished color on $a,b$, with $r\ge1$. Give $K$ its inherited proper coloring $\rho:V(K)\to[r]$. For an integer vector $t\ge0$ of length $r$, let $P_\rho(t)$ be the minimum number of names to assign $t_{\rho(v)}$ names to each $v\in K$, disjoint across edges. Write $|t|$ for the sum of its entries. For two lists of size $s$ at distance $d$ the sharp upper bound on the palette size needed is
$$
          (r+1)s+d-\max_{2|t|\le d}\{|t|-P_\rho(t)\}.                 \qquad (1)
$$
The same graph realizes equality for every $s,d$ and every choice of the names. In particular put $d=s$ to get the entire price sequence after joining the marks.

**Construction.** Add $a,b,c$ to $K$, independent, and two vertices $x_i,y_i$ for each $i\in[r]$. The latter pairs occupy distinct rows, and $v\in K$ lies in row $\rho(v)$. Make every $x_i,y_i$ adjacent to every vertex in every other row. The vertex $c$ sees all rows, $a$ sees $K$ and the $x_i$, and $b$ sees $K$ and the $y_i$. Keep precisely the original edges within $K$. The common neighborhood is exactly $K$. The graph has fractional value $r+1$ by the clique consisting of $c$ and the $x_i$ and the displayed proper coloring. Every graph in the problem maps to it fixing the marks and $K$. Send other vertices of the distinguished color to $c$, and vertices of row $i$ outside $K$ to $x_i$ or $y_i$ according to which mark they see, with either choice if neither.

**Upper bound.** Mark the lists $A,B$ of size $s$ and distance $d$. Reserve $|t|$ symbols from each private difference and split each reserve into groups of sizes $t_i$. Give $c$ any $s$ remaining symbols of $A\cup B$. Give row $i$ a private block of $s-t_i$ new symbols. Use this whole block at every vertex of that row. Complete $x_i,y_i$ from the groups reserved in $B\setminus A,A\setminus B$, respectively. Complete $K$ with its extra $P_\rho(t)$ names. This costs (1) for any maximizing vector.

**Lower bound.** In any extension let $\ell$ count the names at $c$ outside $A\cup B$. Remove the lists of $a,b,c$ from the palette. Among what remains let $m_i$ be the number of different names seen by $x_i$ or $y_i$ and $m_0$ the number seen by none. These pieces are disjoint. Set $t_i=(s-m_i)_+$. Every $x_i$ requires at least $t_i$ symbols of $B\setminus A$ outside the list of $c$, and similarly for $y_i$. Thus $2|t|\le d+\ell$. Every vertex of $K$ has at least $t_{\rho(v)}$ names among the $m_0$, so $P_\rho(t)\le m_0$. Consequently the palette has size at least
$$
 (s+d+\ell)+rs-|t|+P_\rho(t).
$$
If $2|t|>d$, decrease the entries to sum to $\lfloor d/2\rfloor$. This costs at most $\ell$ in the sum, and cannot increase the price on $K$. This proves the lower bound. Empty $K$, unused rows, and $s=0$ are allowed.

## What the fractional bound sees

Without any proper coloring hypothesis, take an $s$-fold coloring on $n\ge 2s$ names, $s>0$. Let $z$ be the number common to $a,b$. With $h=2(n-s)$ we have
$$
    \chi_{hs}(G+ab)\le hn+z(n-z)+\chi_{sz}(K).                         \qquad (2)
$$

To see this, make $h-z$ copies of the old palette. Keep all memberships off the marks. Split the $(h-z)z$ shared names between the two marks so that $a$ loses $z(n-z-s)$ and $b$ loses $z(n-s)$ names. These numbers are nonnegative and have the right sum. Give $a$ a further $z(n-z)$ names and $b$ a further $zn$, all distinct. They now have $hs$ each, disjoint.

The names added at $b$ can represent $z$ entire copies of the old palette, restricted to all ordinary vertices missing $b$. Here ordinary means outside $K$ and the two marks. Those ordinary vertices adjacent to $b$ must miss $a$ and use none of the old shared names. Cover them from the extra names of $a$ by $z$ copies of the old palette with the shared names omitted. Give $K$ the remaining $sz$ memberships separately. This gives (2), since $(h-z)n+z(n-z)+zn=hn+z(n-z)$.

Take a tight fold and write $p=\chi_f(G)\ge2$, $x=z/s$, and $k=\chi_f(K)$. By replication choose the scale in (2) so $sz$ is tight on $K$. It follows that
$$
    \chi_f(G+ab)-p
       \ \le\ \frac{x(p+k-x)}{2(p-1)}
       \ \le\ \frac12+\frac{k}{2(p-1)}.                              \qquad (3)
$$
The second inequality uses $0\le x\le1$ and $p+k\ge2$. Also $k\le p-2+x$ from the original palette. So the first expression improves the overlap bound $x$ whenever $x>0$ and the common neighborhood does not already need all the mass avoiding both marks. Equality of the increase to one is equivalent to $k=p-1$ by joining $K$ to the edge $ab$.

## Sharpness

At $p=r+1$ the right side of (3) is sharp for every $k$ attained by an $r$-colorable graph $L$. In (1) take $K$ to be the disjoint union of $r$ copies of $L$, cyclically permuting the row colors. Then $k=\chi_f(L)$. Combining the colorings of the $r$ copies gives an $|t|$-fold coloring of $L$ on $rP_\rho(t)$ names. Thus $P_\rho(t)\ge k|t|/r$. Formula (1) with $d=s$ gives the reverse inequality to (3). The graph has $3+2r+r|V(L)|$ vertices. With $K$ empty it has $3+2r$.

When the original graph is three-colorable and the marks have different colors in some such coloring, the joined graph is also three-colorable. Otherwise $K$ is bipartite and there are three sharp alternatives. With $K$ empty the joined fractional value is at most $7/2$, with $K$ nonempty independent it is at most $15/4$, and with an edge in $K$ it equals $4$. For the first two classes the extremal named prices are respectively
$$
       3s+d-\lfloor d/2\rfloor,\qquad 3s+d-\lfloor d/4\rfloor .
$$
For the second, take one isolated common neighbor in each row so $P_\rho(t)=\max(t_1,t_2)$. The two examples use seven and nine vertices. The first is planar even with the added edge.

The dependence on the inherited partition of $K$ matters. If all common neighbors in the independent case have the same color, the other row can absorb all the demand at zero cost on $K$, giving the smaller upper bound $7/2$.

## Rational starting values and every intermediate distance

The template has a stronger form. Write $r=p-1$. Let $H,L$ be arbitrary finite graphs of fractional values $r\ge1$ and $0\le k\le r$ respectively. In particular all rational $p\ge3$ are allowed. Take rows indexed by $H$, a left and a right vertex in each. The common neighbors are now the categorical product $H\times L$, a vertex $(i,v)$ belonging to row $i$. Replace “every other row” in the construction by “every adjacent row of $H$.” Keep $a,b,c$ and their adjacencies unchanged. Edges among the common neighbors are exactly the product edges. The order is $3+2|H|+|H||L|$.

At normalized distance $d\in[0,1]$ the exact fractional palette cost is
$$
                   p+\left(\frac12+\frac{k}{2r}\right)d.             \qquad (4)
$$
More precisely every $s$-fold extension at distance $D$ requires at least $ps+(1/2+k/(2r))D$ names. Equality holds simultaneously after multiplying $s,D$ by any sufficiently divisible integer. The graph starts at $p$ and its common neighborhood has value $k$. This also gives sharpness of (3) without any ordinary coloring hypothesis whenever $p-1$ is itself a fractional graph value.

**The counting inequality.** Give $H,L$ optimal fractional vertex weights $\mu,\nu$ of totals $r,k$, so every independent set weighs at most one. An independent set $A$ of $H$ has open neighborhood weighing at least $(r-1)\mu(A)$. Indeed every independent set $I$ disjoint from $A$ and its neighborhood has weight at most $1-\mu(A)$, by adjoining $A$. A fractional coloring of weight $r$ covers that remainder and proves the assertion. The same applies in $L$.

If $U$ is independent in $H$ and $S$ is independent in $H\times L$ with no first coordinate adjacent to $U$, then
$$
           (r-k)\mu(U)+(\mu\times\nu)(S)\ \le\ r.                     \qquad (5)
$$
First include $U\times V(L)$ in $S$. In each column mark as private each occupied cell with no occupied $H$-neighbor in its column. They form an independent set in that column. The other occupied cells form an independent set in each row, since each has a repeat across an $H$-edge. Let the two masses be $A,B$. Charge the missing cells adjacent in their column to a private cell, and the missing cells adjacent in their row to a repeated cell. The two bills cannot overlap. Such an overlap would put a product edge between the two charging cells. Hence
$$
 rk \ge A+B+(r-1)A+(k-1)B=rA+kB.
$$
Every cell over $U$ is private, so $A\ge k\mu(U)$. This proves (5) when $k>0$, and the empty case is immediate. At $U=\varnothing$ this is the fractional product bound of Zhu. The additional term measures exactly how much room compatible ordinary rows can use.

**Lower bound.** Write the outside row counts and center excess as in (1). The private differences give $2\sum\mu_i t_i\le D+\ell$. At each name outside the three top lists take $U$ to be the rows whose ordinary vertices use it, and $S$ the common vertices using it. Summing (5) shows that the number of such names is at least
$$
 \frac{r-k}{r}\sum_i\mu_i m_i+ks
 \ \ge\ rs-\frac{r-k}{2r}(D+\ell).
$$
Adding $s+D+\ell$ proves (4). Inequality (5) at $U=\varnothing$ also certifies the common neighborhood value, since the projection supplies the upper bound.

**Construction at equality.** Split each private difference into a reserve of size $D/2$ and a remainder. Give the center the whole union less the two reserves. Put a tight coloring of $H$ of fold $D/(2r)$ in each reserve for the opposite side. Use a fresh tight coloring of $H$ of fold $s-D/(2r)$ for the whole rows. Complete the common neighbors from $L$ at fold $D/(2r)$ on a separate palette. A common multiple clears all divisibilities, including the tight orders of both graphs.

A direct certificate is useful for composing (4). For one independent set put $X,Y$ equal to its left and right rows and $S$ equal to its common vertices. Use $c_0,u$ for the indicators of containing $c$ and meeting $\{a,b\}$. Then
$$
 (r-k)\big(\mu(X)+\mu(Y)+c_0\big)+2(\mu\times\nu)(S)+(r+k)u \le 2r .
$$
For $u=c_0=0$ use (5) with $U=X\cup Y$. A marked set excludes $S$ and at least one whole side. The center excludes both sides and $S$. Summation over all names proves (4), since $u$ sums to $s+D$. This certificate only charges the **union** of the marked lists. After joining the marks it becomes an ordinary optimal vertex weighting.
