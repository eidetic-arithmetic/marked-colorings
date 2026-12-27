# Three arbitrary weights at the next two orders

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

For every $k\ge4$ and $n\in\{2k+2,2k+3\}$, demand $1+e(S)$
on the $k$-sets with weights of arbitrary total $W$ supported
on at most three points costs exactly $n-2k+2+W$ names.

In fact let $n\ge2k+2$, put $p=n-2k-1$, and suppose $p+2+W$
names suffice. Choose one ordinary name at each ordinary site,
and write $P(A)$ for the names chosen on sites avoiding $A$.
In every ordering there exist disjoint interlacing $(k-3)$-sets
$A,B$ such that
$$
 |P(A)\cup P(B)|\ge p+5,\qquad |P(A)\cap P(B)|\le p-3.
$$
Moreover in **any** ordering of the names, $p+5$ different
names can be read in order alternately from these two lists,
starting at one of them.

Use the [signed chains](Three-Columns-Local.md#the-comparison-sign-disappears)
only through dual dimension $p+4$ on faces with an alternating
subsequence of length $2k-6$. Thus both sides have at least
$k-3$ points and only the local list bound $p+1$ is needed.
At the last step both sides have size $k-3$ and the comparison
symbol has disappeared. By [alternating parity](rainbow-pairs.md#counting-interlacing-pairs),
some chain at this step has an alternating simplex of size $p+5$.
It uses only ordinary names from the indicated lists. Each list
has size at most $p+1$, proving both inequalities. For $p=1,2$
the intersection bound is negative. The ordinary coloring plus
one star per unit gives the matching upper bound.
