# Exception triples down to 672 members

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be an intersecting family of at least **672 five-sets on
fifteen points**. Write $L=1001-|F|$ and at a point $x$ of
maximum degree let $g$ count the members missing $x$.

* Either $F$ lies in a triangle, meaning all members use at
  least two of the same three points,
* or $g\le55$ and a triple occurs in **all but at most two**
  exceptions at $x$.

In the second case a triple misses at most one exception when
$L\le304$. For $g\ge21$, or for $L\le304$ and $g\ge15$, a triple
occurs in every exception. This also holds for $L\le281$ and
$g\ge4$. No maximality assumption is needed.

Run `leancap-run python3 -B wide_fifteen.py`. The
[checker](wide_fifteen.py) uses the
[fourteen-point theorem](wide-fourteen.md#theorem) and the
[general shadow tests](thirteen.py).

## The two ranges

Put $f=|F|$ and use $K(a,k,i)$ for the Kruskal–Katona lower
bound on the $i$-shadow of $a$ distinct $k$-sets. The complements
of the exceptions on the fourteen points off $x$ forbid four-sets
at $x$, so $K(g,9,4)\le L+g$.

If $g\ge221$ this inequality gives maximum degree
$f-g\le1001-K(g,9,4)\le341$.
Every degree is then at least $f-507$. Indeed deleting one
point and retaining at least 508 members would leave a family
on fourteen points with diversity at least $508-341=167$,
contradicting [the gap there](wide-fourteen.md#variance-and-shadows).

Use the [degree variance calculation](thirteen.md#excluding-high-diversity)
with first eigenvalues $252,-126$, subsequent eigenvalues at
least $-21$, and point incidence Gram matrix $715I+286J$.
Writing $d_i$ for the degrees and $\mu=f/3$, we get
$$
  \frac{715}{105}(273f^2/3003-21f)
     \le \sum_i(d_i-\mu)^2
     \le15(341-\mu)(\mu-f+507).
$$
This fails for $672\le f\le1001$. Below 221 the shadow
inequality leaves just $0\le g\le55$ and $166\le g\le220$.

## Finding the triple

In the upper range the [two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
forces two points $y,z$ in every exception. Use `force_points`
with fourteen points, complementary rank nine and the same slopes
as [at fourteen](wide_fourteen.py). A member through $x$ avoiding
$y,z$ would forbid $\binom83=56$ of the $\binom{12}3=220$
possible exceptions. This would leave only 164, a contradiction.
Thus $F$ lies in the triangle on $x,y,z$.

In the lower range the same test forces three common points at
$21\le g\le55$ and, at limit 304, also for $15\le g\le20$.
Use the [prefix enumeration](thirteen.md#small-exception-lists)
for the rest. The symmetry test compares membership patterns on
all fourteen points off $x$. If the exception count is no greater
than the allowed misses plus one, choose a triple inside any
exception, or arbitrarily for the empty family.

| $L$ at most | $g$ | Allowed misses | Prefixes |
|---:|---|---:|---:|
| 281 | 4–14 | 0 | 270 |
| 304 | 3–14 | 1 | 1602 |
| 329 | 4–20 | 2 | 31031 |
