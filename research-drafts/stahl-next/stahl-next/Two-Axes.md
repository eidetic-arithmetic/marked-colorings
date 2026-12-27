# Two distinguished pairs in a minimum matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A ninety bound from sixteen prescribed misses

Partially color the five-sets of twelve points with three colors,
properly on disjoint sets. A matching retains a site if that site
contains no complete pair. Let $M$ minimize the number of retained
misses. Distinguish two of its pairs $a,a'$ and $b_0,b_1$. Call
the eight points of its other four pairs the middle. A transversal
of any selection of pairs takes one point from each.

Suppose the following rules hold.

* The sixteen sites consisting of $a'$ and a full middle
  transversal are missed.
* At a site consisting of $a',b_i$ and a transversal of three
  middle pairs, the only allowed color is $i$.
* At a site consisting of $b_i$ and a full middle transversal,
  the only allowed color is $i$.

**There are at least 90 misses in all.** The colors are $0,1,2$.
A site with one allowed color may be missed. There are no
requirements on the other 80 retained sites. In particular this
handles the [cube palettes](Cube-Extension.md#cube-palettes)
depending only on these two pairs given by
$$
                  (a,b_i)\mapsto\{i,2\},\qquad
                  (a',b_i)\mapsto\{i\}.
$$
Indeed the three rules follow by intersecting at the endpoints.
Up to renaming colors this is the label string $(10)^{16}(34)^{16}$
in [the enumeration](cube_extension.cpp), using the first and
last bit.

Assume a total of $L\le89$ misses. The minimum $m$ on $M$ is at
most $8L/33$ by averaging, hence at most 21. Write $u,v$ for the
numbers missed in the second and third rules. In particular
$u+v\le5$. We will count two groups of outside misses and price
them using three alternative matchings.

## Opposite choices on the middle

Put $h(t)=\lfloor t^2/4\rfloor$. Count a pair of misses from
the second rule as adjacent when they have the same $i$, use
the same three pairs and differ in just one choice. There are
at most $h(u)$ adjacencies by bipartiteness, using parity of the
choices. Likewise the third rule gives at most $h(v)$ adjacencies.

Write the occupancies of the four middle pairs in increasing
order. Let $X$ be the 32 sites entirely in the middle of type
$1112$, and $Y$ their 32 partners consisting of $a,a'$ and the
complementary middle triple. Partners are disjoint. Denote their
numbers missed by $x,y$. Then
$$
                 x+y\ \ge\ 32-u-h(v).                         \tag{1}
$$
Indeed a site of $X$ has its two colors $0,1$ excluded by the
second rule applied to that complementary triple, except for
at most $u$ sites. A site of $Y$ has the same exclusions by
the third rule. For one of these exclusions to fail, both
completions at the unused middle pair must be missed. This
adjacency determines the site of $Y$. Unless an exclusion fails,
the two partners have only color 2 left between them.

Now let $J$ range over the 48 middle four-sets of type $0112$,
and write $J^*$ for its middle complement. Use the sites
$$
        E_{i,J}=b_i+J,\qquad P_J=a+J,\qquad R_J=a'+J ,
$$
with respective miss totals $e,j,r$, counting both $i$ for $e$.
We claim
$$
                 e+2j+r\ \ge\ 48-2h(u).                        \tag{2}
$$
For each $J$ the two witnesses from the second rule
avoiding $J$ for a given $i$ omit the full pair of $J$, oppose its two
single choices and choose either end of its empty pair.
If both are missed, their adjacency determines $J$. Outside
these at most $h(u)$ exceptional indices, $P_J$ can only use
color 2 and $E_{i,J}$ cannot use $1-i$. In this description
each witness is disjoint from $P_J$ and from $E_{1-i,J}$.

For each $J$ with neither $J$ nor $J^*$ exceptional, at least
one of
$$
            P_J,\ P_{J^*},\ E_{0,J},\ E_{1,J},\ R_{J^*}
$$
is missed. Otherwise the two $P$ sites have color 2, so
$E_{i,J}$ has color $i$ by disjointness from $P_{J^*}$.
The last site is disjoint from both $E$ sites and from $P_J$.
Sum over $J$ to prove (2).

## Three matching averages

Number the points $0,1,\ldots,9,A,B$, with $0,1$ standing for
$a,a'$ and $A,B$ for $b_0,b_1$. Use these four matchings.
$$
\begin{array}{c|rrrrrr}
 M   &01&23&45&67&89&AB\\
 M_1 &01&23&45&68&79&AB\\
 M_2 &01&24&35&68&79&AB\\
 M_3 &02&13&46&58&79&AB
\end{array}
$$
Randomize each by the symmetries of the four middle pairs
and by possibly interchanging $A,B$, uniformly. For a site,
let $p_i$ be its retention probability in $M_i$ and $p_0$ its
indicator of retention in $M$. Give the site weight
$$
        w=22+48p_0-9p_1-15p_2-24p_3 .
$$
Write $d_i$ for the mean retained misses in $M_i$ minus $m$.
All are nonnegative by minimality. Thus
$$
             22L=\sum_{\rm misses} w+9d_1+15d_2+24d_3 .         \tag{3}
$$

A type records the bit mask on $0,1$ with weights $1,2$, the
number on $A,B$, then the four sorted middle occupancies.
The symmetries act transitively on each type. Here are its
size $n$ and the four counts $np_i$, obtained simply by testing
the six pairs above on each five-set. The [short calculation](two_axes.py)
can be replayed with `python3 -B two_axes.py`.

| type | $n$ | $np_0$ | $np_1$ | $np_2$ | $np_3$ | $w$ |
|---|---:|---:|---:|---:|---:|---:|
| 000122 | 24 | 0 | 0 | 0 | 6 | 16 |
| 001112 | 32 | 0 | 0 | 0 | 2 | 41/2 |
| 010022 | 12 | 0 | 0 | 8 | 6 | 0 |
| 010112 | 96 | 0 | 16 | 16 | 42 | 15/2 |
| 011111 | 32 | 32 | 16 | 8 | 8 | 223/4 |
| 020012 | 24 | 0 | 0 | 0 | 0 | 22 |
| 020111 | 32 | 0 | 0 | 0 | 0 | 22 |
| 100022 | 6 | 0 | 0 | 4 | 0 | 12 |
| 100112 | 48 | 0 | 8 | 8 | 6 | 15 |
| 101111 | 16 | 16 | 8 | 4 | 2 | 235/4 |
| 110012 | 48 | 0 | 16 | 32 | 18 | 0 |
| 110111 | 64 | 64 | 48 | 32 | 22 | 95/2 |
| 120002 | 4 | 0 | 0 | 0 | 0 | 22 |
| 120011 | 24 | 0 | 0 | 0 | 0 | 22 |
| 200022 | 6 | 0 | 0 | 4 | 0 | 12 |
| 200112 | 48 | 0 | 8 | 8 | 6 | 15 |
| 201111 | 16 | 16 | 8 | 4 | 2 | 235/4 |
| 210012 | 48 | 0 | 16 | 32 | 18 | 0 |
| 210111 | 64 | 64 | 48 | 32 | 22 | 95/2 |
| 220002 | 4 | 0 | 0 | 0 | 0 | 22 |
| 220011 | 24 | 0 | 0 | 0 | 0 | 22 |
| 300012 | 24 | 0 | 0 | 0 | 6 | 16 |
| 300111 | 32 | 0 | 0 | 0 | 2 | 41/2 |
| 310002 | 8 | 0 | 0 | 0 | 6 | 4 |
| 310011 | 48 | 0 | 0 | 0 | 18 | 13 |
| 320001 | 8 | 0 | 0 | 0 | 0 | 22 |

## The last two units

All weights are nonnegative. The sixteen prescribed misses cost
$16\cdot235/4=940$. By (1) and (2),
$$
\begin{aligned}
 22L&\ge 940+\tfrac{41}2(x+y)+\tfrac{15}2(e+2j+r)
           +\tfrac{15}2 r+\tfrac{95}2u+\tfrac{223}4v\\
    &\ge 1956+27u-15h(u)+\tfrac{223}4v-\tfrac{41}2h(v).
\end{aligned}
$$
For $0\le t\le5$ we have $h(t)\le 5t/4$. Since $22L\le1958$,
both $u$ and $v$ vanish, $L=89$ and there are just two units
left over the bound. Thus $x+y=32$, $e+2j=48$ and $r=0$.
All further missed sites have weight zero since every other
positive weight is at least four. In particular $m=16$.

Write $t$ for the number of further misses. We have
$89=16+32+48-j+t$, giving $t=j-7$. The table shows that each
zero-weight site is retained with probability $2/3$ in $M_2$.
The $X,Y$ sites never survive there. Thus
$$
           d_2=4+(48-j)/6+2t/3-16=(3j-52)/6 .
$$
As $j$ is an integer, $d_2\ge0$ requires $j\ge18$, giving
$15d_2\ge5$. This exceeds the two units available in (3),
a contradiction.

## All palettes on at most two axes

More generally, suppose a minimum matching admits complementary
palettes depending on at most two coordinates. **Then $L\ge90$.**
Indeed under $L\le89$ the four palettes on the two distinguished
coordinates are nonempty. An empty one alone would force 32
misses along the four other directions. Hence all are proper.
Along the two displayed axes at most one edge of the four-cycle
can have empty intersection because each such edge costs 16.

There must be a disjoint pair of adjacent palettes. A singleton
is present by opposition. If both neighbors contained its color,
they could not be complementary. On the unique disjoint edge
both ends must be distinct singletons, since a disjoint
singleton and doubleton are complementary and give another
disjoint edge opposite. Call this edge the side $a'$, and
name its singleton colors $0,1$. Opposition gives precisely
the two doubletons on the side $a$. This is the case proved above.
