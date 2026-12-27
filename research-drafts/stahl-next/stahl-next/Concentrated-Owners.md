# Removing near-point labels at sub-square-root total error

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The reduction

Consider $N\ge2ms$ binary labels on the $m$-sets of $[2m]$, each
opposite at complements. Suppose $s$ is a nonnegative integer and
every Johnson edge has label Hamming distance
$$
             D(X,Y)\le 2s+\mathbf1_{h(X)\ne h(Y)}
$$
for a binary coloring $h$. Write $\Delta=N-2ms$. We use absolute
constants throughout, for all sufficiently large $m$.

Give each label an **owner**, a point whose membership indicator or
its negative in sign notation agrees with the label as often as
possible. Write $q_c$ for the probability of error of this signed
approximation on the uniform middle layer. Then
$$
 \sum_c q_c=O(\sqrt m),\qquad
 \sum_{c:q_c\le m^{-1/4}} q_c=O\left(\sqrt{m/\log m}\right).   \tag{1}
$$
In fact we obtain $\sum_c q_c\sqrt{\log(1/q_c)}=O(\sqrt m)$,
with a zero summand at $q_c=0$.

Remove all the labels with $q_c\le m^{-1/4}$, leaving
$M=O(m^{3/4})$ labels. If $s_i$ removed labels have owner $i$, put
$a_i=(s-s_i)_+$. Write $e_i(X)$ for the number of removed labels
with owner $i$ in error at $X$, and put $Q=\mathbb E_X\sum_i e_i(X)$.
Then
$$
 \begin{aligned}
 Q&=O(\sqrt{m/\log m}),\\
 \sum_i a_i &\le M-\Delta+O(1+Q),\\
 D_{\rm left}(X,Y)&\le a_i+a_j+\mathbf1_{h(X)\ne h(Y)}
      +e_i(X)+e_j(X)+e_i(Y)+e_j(Y)
 \end{aligned}                                                    \tag{2}
$$
on an exchange of $i,j$. The point weights $a_i$ are thus supported
on $O(m^{3/4})$ points. The estimate is a reduction to an edge
problem with errors. It does not by itself give $\Delta=o(\sqrt m)$.

## A preliminary bound on the sum of errors

Use sign notation and let $W_1(f)$ be the squared projection norm
of a label $f$ onto the linear span of the point signs
$\epsilon_i(X)=2\mathbf1_{i\in X}-1$ under uniform measure.
We first show
$$
                    \sum_c (1-W_1(f_c))=O(\sqrt m).             \tag{3}
$$
Take $t=\lfloor m/4\rfloor$. The
[sphere coupling](Sphere-Coupling.md#the-sphere-inequality)
gives mean distance $D_t\le2st+O(\sqrt m)$ for the labels at
Johnson distance $t$. In the [Johnson spectrum](Loaded-Paths.md#spectrum-of-one-name)
the disagreement multiplier there is $t/m$ at level one and is
at least $t/m+c_0$ at every odd level $j\ge3$ for an absolute
$c_0>0$.

For the last assertion apply the distance-$t$ averaging operator to
$$
          u_j(X)=2^{-j}\prod_{i=1}^j
                        (\epsilon_{2i-1}(X)-\epsilon_{2i}(X)).
$$
This is a pure level-$j$ function since it has degree at most $j$ and
exchanging the entries of an unused pair makes it orthogonal to
each monomial of lower degree. Evaluate at a set $X$ containing
the first but not the second member of each pair. The absolute
eigenvalue is bounded by the probability that a random set at
distance $t$ still separates the first three pairs. The deletion
and insertion samples are independent, each of size $t$ from $m$.
Their selection indicators on three fixed elements converge to
independent Bernoulli variables of parameter $1/4$. Thus the
probability tends to $(10/16)^3<1/2$, giving the stated gap by
the formula for the disagreement multiplier. Summing over the
labels and using $N\ge2ms$ gives (3).

Here are details of the linear approximation step
$q_c=O(1-W_1(f_c))$. For a sign $f$ with linear projection
$L=\sum_i b_i\epsilon_i$, choose $\sum_i b_i=0$ and write
$\delta=1-W_1(f)$. Then
$$
  \mathbb E L^2=\frac{2m}{2m-1}\sum b_i^2=1-\delta,\qquad
  \mathbb E(f-L)^2=\delta .
$$
Linear forms have uniformly bounded fourth and sixth norms in
terms of their second norm. Indeed, take a uniform perfect
matching and a random transversal. Conditioned on the matching
the form is a sum of independent signs with coefficients
$b_i-b_j$ for the matched pairs, whose squared sum is at most
$2\sum b_i^2$. Expanding even moments of orders four and six gives
the bound, since only even multiplicities survive.

Along any sequence $m\to\infty$, $\delta\to0$, one has
$\mathbb E L^4\to1$ by Cauchy–Schwarz on $(L-f)(L^3+L^2f+Lf^2+f^3)$.
Let $V=\sum_{ij\text{ matched}}(b_i-b_j)^2$. Conditional fourth
moments give
$$
  \mathbb E L^4=3\mathbb E V^2-
                     2\mathbb E\sum_{ij\text{ matched}}(b_i-b_j)^4.
$$
As $\mathbb E V\to1$, the last expected sum has lower limit at
least one. But it equals
$$
       \frac{2m\sum b_i^4+3(\sum b_i^2)^2}{2m-1}.
$$
Thus $\sum b_i^4\to1$ and $\max b_i^2\to1$. The projection and
then $f$ approach a signed point $g$ in second norm, so the
least error probability $q$ tends to zero.

For a unit linear form $v$, Hölder gives
$|\mathbb E (f-g)v|\le C q^{3/4}$ with $g$ the closest signed
point. Hence $4q=\|f-g\|_2^2\le\delta+C^2 q^{3/2}$. This proves
$q=O(\delta)$ uniformly for large $m$, since a sequence violating
such a bound would have $\delta\to0$ and therefore $q\to0$.
This proves the first part of (1).

## Counting excess owners

For any sublist of at least $2ms-o(m)$ labels with $s_i$ owners
at $i$ and total error $Q=O(\sqrt m)$, one has
$$
                          \sum_i(s_i-s)_+=O(1+Q).                \tag{4}
$$
Indeed if $q_i^*$ is the sum of the error probabilities at
owner $i$, then for every distinct $i,j$
$$
                 s_i+s_j\le2s+1+4(q_i^*+q_j^*).
$$
Sample a uniform edge moving $i,j$. Each endpoint is uniform
conditional on separating these points, an event of probability
at least $1/2$. Every moving owner changes label unless in error
at one of the endpoints. For $l\ge2$ points with $s_i>s$, sum
the inequality over pairs of these points and use integrality
to absorb $l/2$ into half the excess. With just one such point $i$, some other
point has $s_j\ge s$ for large $m$. Otherwise the lone excess
$u=s_i-s$ satisfies
$$
    u+o(m)\ge\sum_{j\ne i}(s-s_j)
                  \ge (2m-1)\max(1,u-1-4Q),
$$
which is impossible. The edge inequality with this $j$ proves (4).
Both the full list and the removed list meet these hypotheses
by the first part of (1), since $M=O(m^{3/4})$.

Applied to the full list, (4) implies
$\sum_i|s_i-s|=O(\sqrt m)$ since $N\ge2ms$. Applied to the
removed list it gives the second bound of (2) by subtraction.
The edge bound in (2) follows by retaining just the contributions
of the moving owners among the removed labels.

## A matrix of changes at one vertex

Now use **all** labels, with the full list of owner counts $s_i$.
Write $r_c=f_c g_c$ where $g_c$ is the chosen signed point, so
$r_c=-1$ indicates an error. Take a uniform $m$-set $X$. Regard
the changes of $r_c$ from $X$ as an $m$ by $m$ matrix of lists.
The entry at $(i,j)$ for $i\in X$, $j\notin X$ lists the changed
$r_c$ on going to $X-i+j$. Write $l_{ij}$ for its length and
$t_{ij}$ for the number of listed labels with owner $i$ or $j$.
Then
$$
       D(X,X-i+j)=s_i+s_j+l_{ij}-2t_{ij}.
$$
For a uniform entry the expected $t_{ij}$ is $O(1/\sqrt m)$,
since each moving owner in error at an endpoint is counted with
probability at most $1/m$ there, and the two endpoints have the
same law. The expected $|s_i-s|+|s_j-s|$ is also $O(1/\sqrt m)$.

Discard entries with $s_i\ne s$, $s_j\ne s$, or $t_{ij}>0$.
The expected number of listed changes discarded per uniform
entry is $O(1/\sqrt m)$ by
$l_{ij}\le 1+|s_i-s|+|s_j-s|+2t_{ij}$ and integrality.
Each surviving entry is empty or a single label whose owner
is neither its row nor its column.

In a fixed row, draw an arrow from each occupied entry to the
column of its label's owner if that column is occupied in the
row. Two occupied entries with different labels must have an
arrow between them. Indeed their endpoints are adjacent by
exchanging the two columns. Their error signs differ exactly
in the two listed labels, so unless at least one has a moving
owner the Hamming distance of the original labels would be
$2s+2$. The owner cannot be the entry's own column. Since the
outdegree is at most one, if there are $v>0$ entries and the
largest multiplicity is $w$, then
$$
                       v(v-w)/2\le v .
$$
Thus all but at most two entries have the same label. The
identical argument in each column uses the exchanged rows.
Discard the exceptions in rows and columns, at most $4m$ more
entries. Now every row and every column has at most one label.

Take a uniform perfect matching between $X$ and its complement.
Write $k_c$ for the number of its edges changing $r_c$. We have
$$
                     \sum_c\mathbb E\sqrt{k_c}=O(\sqrt m).     \tag{5}
$$
Indeed discarded entries contribute at most their total number
of listed changes sampled, of expectation $O(\sqrt m)$. For
the remaining entries let label $c$ occupy $u_c$ rows and $v_c$
columns. Its expected number sampled is at most $u_cv_c/m$.
Use Jensen and
$\sum_c\sqrt{u_cv_c/m}\le\sqrt m$ by Cauchy–Schwarz.


## Small sets in the matched cubes

We give the needed boundary estimate directly. On a uniform
discrete cube let $A$ have probability $p$, and let $k(x)$
count the incident edges crossing $A$. Then
$$
             p\sqrt{\log(e/p)}\le p+C\mathbb E\sqrt{k(x)}.     \tag{6}
$$
Use $F(u)=u\sqrt{\log(e/u)}$ on $[0,1]$, with $F(0)=0$.
There is an absolute constant $C$ such that for $0\le a\le b\le1$,
$h=b-a$,
$$
 F((a+b)/2)\le
  \tfrac12\left(\sqrt{F(a)^2+C^2h^2}
                 +\sqrt{F(b)^2+C^2h^2}\right).                 \tag{7}
$$
Indeed for $b>0$ the concavity gap on the left relative to the
mean of $F(a),F(b)$ is $O(h^2/F(b))$. For $a\ge b/2$ this follows
from $|F''(u)|\le1/(u\sqrt{\log(e/u)})$. Otherwise subtract the
linear function $u\sqrt{\log(e/b)}$. The remaining function on
$[0,b]$ is nonnegative and at most
$u\log(b/u)/\sqrt{\log(e/b)}\le b/\sqrt{\log(e/b)}$, as needed.
Since $h\le F(b)$, the second square root alone supplies the
gap for sufficiently large $C$ by rationalization.

For $v$ taking values in $[0,1]$ use (7) successively to obtain
$$
          F(\mathbb E v)\le
          \mathbb E\sqrt{F(v)^2+
                        C^2\sum_i(v(x)-v(x^i))^2}.
$$
Indeed split into the last bit's two slices. Apply (7) to the
two means, use induction inside each square root, and move the
remaining expectation outside the Euclidean norm by convexity,
bounding the difference of means by the mean absolute difference.
The indicator of $A$ gives (6).

A uniform $X$ and uniform matching between $X$ and its complement
are equivalently a uniform perfect matching and then a uniform
transversal. Apply (6) to the error set of one label in this
matched cube. It remains to see why the cube probability $p$
of this set cannot typically be large when its full layer
probability $q$ is small.

Take two independent random transversals of the same random
matching. Given the first one, the second has distance distributed
as $\operatorname{Bin}(m,1/2)$ and is uniform conditional on the
distance. For two independent uniform layer sets the corresponding
distance law is $\binom mt^2/\binom{2m}m$. Write $b_t$ for the
binomial law. The ratio of the two masses is
$\binom{2m}m/(4^m b_t)$. Outside
$$
             |t-m/2|\le\sqrt{m\log(1/q)}/10
$$
the binomial mass is at most $2q^{1/50}$ in total by the
exponential bound for sums of independent signs. Inside, for
$0<q\le1$ with a nonempty error set, Stirling's formula gives
$b_t\ge c m^{-1/2}q^{1/20}$. Indeed $\log(1/q)\le 2m\log 2$,
so $u=t/m$ lies in $[1/3,2/3]$, where
$u\log(2u)+(1-u)\log(2(1-u))\le 5(u-1/2)^2$ by differentiation.
Thus the ratio is $O(q^{-1/20})$. The conditional probability
that the second transversal is an error is at most
$2q^{1/50}+O(q^{19/20})$ for every first transversal. This proves
$$
                       \mathbb E p^2=O(q^{1+1/50}).
$$
Consequently $\mathbb E[p\mathbf1_{p>q^{1/100}}]=O(q^{1+1/100})$.
Since $\mathbb E p=q$, averaging (6) gives
$q\sqrt{\log(1/q)}\le C'(q+\mathbb E\sqrt{k_c})$, first for
small $q$ and then for all $q$. Summing and using (5) and the
preliminary error bound finishes (1).
