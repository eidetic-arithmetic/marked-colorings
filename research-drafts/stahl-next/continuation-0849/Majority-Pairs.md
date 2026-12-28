# Two deleted points for majorities of any size

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the simultaneous omission tests.

[The coupling theorem](Majority-Coupling.md) strengthens the conclusion to an absolute positive density.

Work at width two, $n=2k+2$ with $k\ge2$. Every $k$-site $S$ needs $1+e(S)$ names, and there are $3+e(N)$ names. The marks $e_i$ are arbitrary nonnegative integers. Each name has an intersecting family $\mathcal F_c$ of sites. There is no maximality or exactness assumption.

A name can be assigned to one of the following roles.

* A majority on a specified odd set $T_c$, where $|T_c|=2r_c+1$, $1\le r_c\le k-1$. Every site carrying the name must use at least $r_c+1$ points of $T_c$.
* A name with a specified center $i$. Count one exception for each site carrying the name without $i$.

Write $D$ for the total number of exceptions of the second kind, with multiplicities. Write $B=\binom{2k}k$.

**Theorem.** For every such assignment in a saving,
$$
                  \frac{2D}B>\frac5{6k+2}.                         \tag{1}
$$
In particular there is no saving consisting entirely of majorities and families with at most one exception from a star, in any mixture. Both assertions allow arbitrary marks and arbitrarily many names. The majority sizes need not be bounded independently of $k$.

## A pair test

For any two points $i,j$, split $N-\{i,j\}$ uniformly into two complementary $k$-sets. At most $1+e_i+e_j$ names may miss both, by adding the two demands. Let $A$ count the majorities. Write
$$
  u_i=e_i-\#\{\text{names centered at }i\},\qquad
  \epsilon_i=\frac2B\sum_{c\text{ centered at }i}
                         |\mathcal F_c\setminus\mathcal S_i|,
  \qquad
  \epsilon=\sum_i\epsilon_i=2D/B .
$$
Here $\mathcal S_i$ is the full star. We have $\sum u_i=A-3$, and the $u_i$ may a priori be negative. Every name centered at $i$ or $j$ misses both sites unless an exception occurs. The probability that any such exception occurs and the expected number of such names spared are each at most $\epsilon_i+\epsilon_j$.

For a majority of size $2r+1$, put
$$
                         p_r=4^{-r}\binom{2r}r.
$$
Its probability of missing both sites is at least $|T_c\cap\{i,j\}|p_r$. For one deleted point the other $2r$ points have to split evenly, with probability
$$
       \frac{\binom{2r}r\binom{2k-2r}{k-r}}{\binom{2k}k}
                 = p_r\frac{p_{k-r}}{p_k}\ge p_r.
$$
For two deleted points, the remaining $2r-1$ have to split as $r,r-1$ in either order. The probability equals $2p_r p_{k-r+1}/p_k\ge2p_r$. For example one can compute it by requiring an even split of $2r-2$ and tracking the last point, or directly by the binomial formula. Here $p_r$ is decreasing.

Consequently, with
$$
                z_i=\sum_{c:\ i\in T_c}p_{r_c}-u_i-\epsilon_i,
$$
we have
$$
         z_i+z_j\le1\quad(i\ne j),\qquad
         \sum_i z_i\ge\tfrac12 A+3-\epsilon .                    \tag{2}
$$
Indeed $(2r+1)p_r\ge3/2$, as is seen at $r=1$ and by taking successive ratios.

## A simultaneous test of two names

If $u_i=u_j=0$ and $i,j$ belong to two distinct majorities respectively, then
$$
                        \epsilon_i+\epsilon_j\ge\frac1{3k+1}.       \tag{3}
$$
Delete $i,j$. To force the two names to miss both sites it suffices to split **two prescribed even subsets** of the remaining points evenly. Use the remaining portion of each majority if even, and remove an arbitrary further point if odd. In the latter case an even split forces one of the allowed splits of the odd set. This is sufficient even when the names occur on only part of the majorities.

For completeness, each prescribed set can be replaced by its complement to have size at most $k$. For a uniform $k$-set among $2k$ points, the count in the first set is symmetric unimodal about the required integer mean and has variance at most $k/4$. Conditional on splitting it evenly, the two halves within and outside it are chosen independently and uniformly. The count in the second set is now the sum of two independent symmetric unimodal hypergeometric variables with integer total mean and variance at most $k/4$. Indeed a sample of half a block hits a fixed $d$-subset with variance at most $d/4$, by the nonpositive covariances. The symmetric unimodality follows from the binomial ratios, and is preserved by convolution since each such distribution is a mixture of uniforms on centered integer intervals, allowing half-integer centers.

A symmetric unimodal integer law centered at an integer with variance $v$ assigns the center at least $(12v+1)^{-1/2}$ mass. In the interval mixture just used, an interval of length $L$ has variance $(L^2-1)/12$ and center mass $1/L$, so this follows by convexity. Both required splits together therefore have probability at least $1/(3k+1)$, including when one of the sets is empty. On that event, at least one name centered at $i$ or $j$ must be spared by an exception, since their centers and the two missed majorities exceed the pair allowance. This proves (3).

## Removing the centers

Assume $\epsilon\le5/(6k+2)$. First all $u_i$ are nonnegative. Otherwise $z_i\ge1-\epsilon$ at one point, giving
$$
      \sum_j z_j\le z_i+(n-1)(1-z_i)\le1+(n-2)\epsilon .
$$
This contradicts (2) since $(n-1)\epsilon<2$ for $k\ge2$.

Let $J$ consist of every point with $u_i>0$ and every point with $\epsilon_i\ge1/(6k+2)$. There are at most $A-3$ of the former, by integrality, and at most five of the latter. Thus $|J|\le A+2$. By (3), if at least two points outside $J$ occur in majority sets, **one and the same majority is the only one meeting the exterior**. If at most one exterior point occurs, add it to $J$. There are now two cases.

* All majorities lie in $J$ and $|J|\le A+3$. Then $\sum_{i\in J}z_i\ge A/2+3-\epsilon$.
* All but one lie in $J$ and $|J|\le A+2$. Then $\sum_{i\in J}z_i\ge3(A-1)/2-(A-3)-\epsilon=A/2+3/2-\epsilon$.

As $A\ge3$, in each case $J$ contains a majority, so summing the pair bound gives $\sum_{i\in J} z_i\le|J|/2$. Both cases contradict $\epsilon<1/2$. This proves (1).

## One exception from a star

For a centered family with one exception, the deficit from the size of a full star is at least
$$
                       \binom{k+1}{k-1}-1=(k-1)(k+2)/2.
$$
Indeed all sites through the center and disjoint from the exception are unavailable. The total deficit of all names is at most $(k-2)\binom{2k+2}k/(2k+2)$ by adding all site demands, and every individual deficit is nonnegative by Erdős–Ko–Rado. Thus if each centered family has at most one exception, then
$$
   \epsilon\le\frac{4(k-2)(2k+1)}{(k+1)(k-1)(k+2)^2}
                    \le\frac5{6k+2} ,
$$
contrary to (1). The last comparison follows by expanding about $k=2$.

The simultaneous split test is the part specific to majorities. The two averaged inequalities and the argument removing centers apply whenever the chosen classes have nonnegative weights of total at least $3/2$ per class, each pair sum lower bounds its probability of omission on the corresponding split, and two different classes with positive weights at the respective points can be missed together with probability at least $1/(3k+1)$. Those conditions are not proved for general intersecting families.

## A larger exception allowance at growing rank

In fact the same argument gives the additional bound
$$
                           \epsilon\ge\frac1{14 k^{1/4}}.          \tag{4}
$$
This bound is uniform over the majority sizes. If all the $r_c$ lie in $[r,R]$, then with nonnegative $u_i$ one has the stronger $\epsilon\ge (r/R)^{1/4}/14$. In particular the allowed total diversity is a fixed positive fraction of the layer when the majority sizes are comparable and there are no negative residual marks.

The proof needs the more precise form of (3). If two distinct majority names of indices $r,t$ are both hit by the deleted pair of zero-mark points, then
$$
              \epsilon_i+\epsilon_j\ge
                  \frac1{\sqrt{(6r+1)(6t+1)}}.                   \tag{5}
$$
Indeed the two even subsets used there have sizes at most $2r,2t$ respectively, so use those bounds in the variance calculation. The two majority sets can both be hit by the **same** deleted point.

We may suppose $\epsilon<1/2$. By (2) on all points we have $A\le n-6$. Further
$$
                   u_i+u_j\ge-1\qquad(i\ne j)
$$
by integrality and the first inequality of (2). In particular there is at most one negative mark. Were it $-a$ with $a\ge2$, then $A\ge3-a+(n-1)(a-1)\ge n$, impossible. Thus either all marks are nonnegative and $A\ge3$, or one mark is $-1$ and $A\ge2$.

Write $J=\{i:u_i\ne0\}$. Call a majority name $c$ large outside $J$ if
$$
                          p_{r_c}|T_c\cap J|<3/2 .
$$
Each such name has at least $r_c$ members outside $J$. Indeed $p_r\ge1/(2\sqrt r)$ by the successive ratios, and $p_r\ge 3/(2(r+2))$ since $r+2\ge3\sqrt r$ for $r\ge4$, with the three smaller cases immediate. Thus $|T_c\cap J|<r_c+2$.

If $A\ge3$ then at least **three** names are large outside $J$. To see this put
$$
              W=\sum_c p_{r_c}|T_c\cap J|
                =\sum_{i\in J}z_i+A-3+\sum_{i\in J}\epsilon_i .
$$
We claim $W<3(A-2)/2$, which proves the assertion. If all marks are nonnegative and $|J|\ge2$, this follows by $|J|\le A-3$ and the pair bound. If $J$ is empty the claim holds immediately. For one point $i$ in $J$, use the pair bound with any zero-mark point to get $W\le A-2+\epsilon$. If one mark is negative, write it as $u_i=-1$. For $A\ge3$ we have $2\le |J|\le A-1$ and $z_i\ge 1-\epsilon$. Hence
$$
     \sum_{j\in J} z_j\le1+(|J|-2)\epsilon,\qquad
     W\le (A-2)(1+\epsilon)<3(A-2)/2 .
$$

For two names large outside $J$ with indices $r\le t$, take the least $\epsilon_i$ among exterior points of the first set. This costs at most $\epsilon/r$. For $t\ge2$ take a point $j\ne i$ in the second set outside $J$ at cost at most $(\epsilon-\epsilon_i)/(t-1)$. Their total cost is at most $\epsilon(1/r+1/t)$, since $r\le t$. If $r=t=1$ just take one exterior point from each set, supplementing by any other zero-mark point if they coincide. Such points are available by the bound on $A$ and $|J|$. Thus (5) gives
$$
                 \epsilon\ge\frac{1}{14}\sqrt{r/t}.              \tag{6}
$$
For any three of the names above, order their indices $r_1\le r_2\le r_3$. One of the consecutive ratios $r_1/r_2,r_2/r_3$ is at least $1/\sqrt k$. This proves (4) and also the comparison of majority sizes.

If $A=2$ then the unique negative point $i$ is the whole of $J$. Both majority names are large outside $J$. For the smaller index $r$ take $j$ in its majority set outside $J$. The pair bound gives $\epsilon\ge p_r\ge1/(2\sqrt r)$ because $u_i+u_j=-1$. Multiplying this with (6) for the two names gives $\epsilon^2\ge1/(28\sqrt k)$, more than required.

## Large families of exceptions at individual centers

As a consequence the result permits some superpolynomial numbers of exceptions in a single name, uniformly over how many such names occur. Suppose every non-majority name has a center at which its number of exceptions is at most
$$
                       \binom{k+1+l}{k+1},
$$
where $l$ is a nonnegative integer. By Kruskal–Katona in its binomial form, the $d$ exceptions at that center exclude at least
$$
                     d\cdot \frac{k(k+1)}{(l+1)(l+2)}
$$
through-center sites. Indeed complement the exceptions on the $2k+1$ other points, and take the shadow from $k+1$ down to $k-1$. For $d=\binom{x}{k+1}>0$ the ratio is at least $k(k+1)/((x-k)(x-k+1))$ and $x\le k+1+l$. Thus one may take $l=\lfloor k^{7/8}/10\rfloor$ for all sufficiently large $k$. The total budget on deficits is at most $\binom{2k+2}k/2<2B$ and every exception now costs at least $(100-o(1)) k^{1/4}$ in deficit. Consequently $2D/B\le (0.04+o(1)) k^{-1/4}$, contrary to (4). In particular at least one name outside the allowed majorities must have diversity $\exp(\Omega(k^{7/8}\log k))$ or more.
