# One change on twenty-four points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**Every antipodal two-coloring of the twelve-sets on 24 points has
a shortest Johnson path to a complement with only one change.**
By [the path equivalence](Cut-Paths.md#relation-to-instability-in-consensus)
this gives a monochromatic geodesic of length eleven. The proof
applies to arbitrary antipodal signs. It uses no palettes.

## A quadratic choice on the two cliques

In the [two-clique comparison](Two-Sphere-Rows.md#the-finite-comparison)
we may replace the random variable $C_{a,r}$ everywhere in (2)
by the following variable, with the same law of $x$ and with
$y=a-x$, $s'=n-r$:
$$
    p=(r-x)y,\quad q=x(s'-y),\quad z=1-\frac{\min(p,q)}{\max(p,q)},
    \qquad
    H_{a,r}=\begin{cases}
                  z^2 & p\ge q,\\
                  -z & p<q.
              \end{cases}                                         \tag{1}
$$
Thus $p,q$ are the two directed counts of changing steps, taking
the observed step to have the first direction.

In fact on a complete bipartite graph let $u_+,u_-$ be the mean
truncated increases on the two directions of change as in the
[comparison](Two-Sphere-Rows.md#on-a-complete-bipartite-graph).
Take the more frequent direction first, so $p\ge q$. Then
$$
                      p u_+ +q u_- \le p z^2 u_+ -q z u_- ,
$$
since $p(1-z^2)=q(1+z)$ and $u_++u_-\le0$ when both occur.
For $q=0$ this is equality. Thus each changing step gets a
coefficient $z^2$ or $-z$ according to whether it belongs to
the more or less frequent direction, with coefficient zero on
a tie. On averaging over the two cliques and using the absolute
value bound on the truncated increase, the rest of the argument
is unchanged.

## Four steps in the middle

Take $m=12$, $n=13$ and use $F_i=G_i$, the mean minimum changes
on shortest paths at distance $i$. Apply (2) of the
[two-clique comparison](Two-Sphere-Rows.md#the-finite-comparison)
with (1) here, giving unit weight to radii $5,6,7,8$.
The symmetrized terms coincide for $r$ and $n-r$. Indeed
$H_{n-a,n-r}$ has the law of $H_{a,r}$ under $x\mapsto s'-y$,
which reverses both the split and the colors.

With $K_{ab}$ as in that comparison and independent samples of
$H$ within each absolute value, we obtain
$$
      G_8-G_4\le
       \max_{1\le a,b\le12} K_{ab}\!
       \sum_{r=5}^6\!\!
       \sum_{(i,j)=(a,b),(13-a,13-b)}
                   \mathbb E\left|\frac{H_{i,r}+H_{j,r}}2\right|
             =\frac{10022}{14157}<\frac{71}{100}.                \tag{2}
$$

## Four steps at either end

Let $p_i$ be the probability of different colors at distance $i$.
By the [second four-step inequality](Four-Exchanges.md#two-four-step-inequalities),
$$
        2G_4\le 2\left(\frac15+p_1+\frac{p_2}4+
                             \frac{p_3}4+\frac{5p_4}{16}\right).
$$
By the [slice decomposition](Twenty-Points.md#distance-averages-on-a-slice),
the right side is bounded by the maximum at the six odd levels
$j=1,3,\ldots,11$, namely $21667/9504<228/100$.
Both numerical maxima are verified by [the rational checker](twelve_signs.py).
Run `python3 -B twelve_signs.py` in this folder.

Split a path to a complement at a uniform set at distance eight
from the starting set. For a uniform start this gives uniform
pairs at distances eight and four, so $G_{12}\le G_8+G_4$.
Combining the last two bounds gives $G_{12}<3$. Antipodality
makes each minimum odd, proving the claim.
