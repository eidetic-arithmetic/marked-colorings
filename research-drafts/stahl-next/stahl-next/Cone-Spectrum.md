# Sharp cost when opposite misses have a common point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The coloring theorem

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. Call an uncolored set a miss. At a
miss label pairs of exterior points by the colors of the other
five exterior points whenever colored. Call the miss active if
there is a triangle labeled with all three colors.

Suppose

* every six-set contains a colored site,
* every active miss has a four-face in no other miss, and
* for each inactive miss there is an exterior point in every
  miss disjoint from it.

**There are at least 90 misses.** There is no further restriction
on the number of disjoint partners, on shared faces or on the
cycle space. The bound is attained by strict majorities on
disjoint blocks of sizes $5,3,3$. The misses use the spare and
take $2,1,1$ points in the blocks, so each has a private face
on deleting the spare. Of the six facets of any six-set, at
least one omits the spare and is colored.

Assume fewer than 90. The [square calculation](Cone-Squares.md#the-bounds)
produces a graph $R$ on inactive misses satisfying the hypotheses
below. For the last hypothesis at an edge $C,D$, take $r$ to
be any cone point of $C$, lying in $D$. The two replacements
of $r$ in $D$ by the unused points are colored, since they
are disjoint from $C$ and omit $r$. The following obstruction
therefore proves the coloring theorem.

## An obstruction for a graph of disjoint pairs

Let $\mathcal F$ consist of $m$ five-sets on a twelve-point
ground $U$. Let $R$ be a graph on them supported on disjoint
pairs. At $D$ write $V_D=U\setminus D$. Let $G_D$ be the
graph on $V_D$ whose edges are $V_D\setminus C$ for neighbors
$C$ of $D$. Assume

1. in every order an odd number of edges of $R$ interlace,
   meaning the two endpoints alternate on their union,
2. $PRP^{\mathsf T}=0$ modulo two for the four-face incidence
   matrix $P$ with the members as columns,
3. each $G_D$ is bipartite on six points with a seventh isolated,
4. for every $ij\in G_D$ some $r\in D$ has both
   $D-r+i,D-r+j$ outside $\mathcal F$.

**Then $m\ge91$.** In particular the obstruction can be applied
to the family consisting only of the endpoints of the edges.

The proof counts ordered pairs in $\mathcal F$ meeting in one
point. Write $N$ for their number. We will show
$$
              41580\le316m+5N, \qquad
              N\le10m+\frac{165}{792}m^2 .                  \tag{1}
$$
Together they give $41580\le366m+25m^2/24$, which fails
even at $m=90$.

### The upper bound from the Johnson scheme

For completeness let $A$ be the real matrix of intersection size
one on all 792 five-sets. For a $j$-set $I$, write $f_I(C)=[I\subset C]$.
These vectors span nested spaces for $0\le j\le5$ since
summing over the one-point extensions of $I$ gives
$(5-j)f_I$. If $t=|I\cap C|$, the value of $Af_I$ at $C$ is
$5\binom{7-j}{4-j}$ for $t=0$, $\binom{8-j}{5-j}$ for $t=1$,
and zero for $t\ge2$. Binomial coefficients with negative lower
index vanish. Expanding in $\binom t i=\sum_{J\subseteq I,\ |J|=i}f_J(C)$,
the coefficient of $f_I$ is
$$
         (-1)^j\left(5\binom{7-j}{4-j}-j\binom{8-j}{5-j}\right).
$$
Thus on the successive quotients the eigenvalues are
$175,-65,10,10,-11,5$. By symmetry of $A$ its quadratic form
off the constants is bounded above by ten times squared norm.
Apply this to the indicator of $\mathcal F$ after subtracting
its mean. This gives the asserted upper bound on $N$.

### Paths with one exchange

For $D\in\mathcal F$ and $r\in D$ put
$$
             K_r=\{x\in V_D:D-r+x\notin\mathcal F\}.
$$
The five sets $K_r$ cover all edges of $G_D$ in the sense that
each edge lies in one of them. This is hypothesis 4. Moreover
**no $K_r$ contains a triple inducing oddly many edges of $G_D$.**
Indeed for such a triple let $B$ be the other four points of
$V_D$. Entry $(D,B)$ of $RP^{\mathsf T}$ is one. The sum of
the rows extending $D-r$ is zero by hypothesis 2, so some
$D-r+x$ in the family also has a one in column $B$. This
requires $x\notin B$, proving the claim.

For an oriented edge from $D$ to $C$, let $e=V_D\setminus C$.
For $r\in D$ put
$$
  a_{e,r}=|V_D\setminus(K_r\cup e)|,\qquad
  f_{C,D,r}=(RP^{\mathsf T})_{C,D-r}\in\{0,1\}.
$$
Count paths $C,D,M$ with $M=D-r+x\in\mathcal F$ and $x\in C$.
There are $a_{e,r}$ choices, each ending at a set meeting $C$
in one point. Conversely given $C,M$ meeting in $x$, the possible
middle vertices are exactly the neighbors of $C$ containing
$M-x$. Their number is the number of edges of $G_C$ on the
remaining triple, at most two by bipartiteness. Its parity is
$f_{C,D,r}$ on each such path. Thus giving every path weight
$1+f_{C,D,r}$ charges the ordered pair exactly two if reached.
We obtain
$$
       \sum_{D}\sum_{C\sim D}\sum_{r\in D}
              a_{e,r}(1+f_{C,D,r})\le2N .                    \tag{2}
$$

For nonnegative integers $a$ and bits $f$,
$$
                  a(1+f)\ge a-[a=0]+f .
$$
At one $r$ with $e\subseteq K_r$ we can add a bonus.
Here $f_{C,D,r}=1$ since neither other extension of $D-r$
disjoint from $C$ belongs to $\mathcal F$. Also
$a_{e,r}=7-|K_r|\ge1$ since an edge together with the isolated
vertex gives an odd triple. Thus the bonus $6-|K_r|$ is valid.

The $f$ terms can be summed from the other end of the path.
For fixed $C$ with $D$ a neighbor corresponding to edge $ij$
of $G_C$, there are
$$
               7-\deg_{G_C}(i)-\deg_{G_C}(j)
$$
choices of $r\in D$ with $f_{C,D,r}=1$. The triple $i,j,r$
must induce only its original edge, and $i,j$ have no common
neighbor.

### One local inequality

Here is the resulting lower bound for (2) as a function of
the seven-point graphs. For $G$ on $V$ call $K\subseteq V$
allowed if it contains no triple inducing oddly many edges.
For each such $K$ write
$$
 \begin{aligned}
   a_e(K)&=|V\setminus(K\cup e)|,\\
   c(K)&=\sum_{e\in G}\big(a_e(K)-[a_e(K)=0]\big).
 \end{aligned}
$$
Put
$$
 L(G)=\sum_{ij\in G}(7-\deg(i)-\deg(j))
    +\sum_{e\in G}\min_{K\supseteq e}(6-|K|)
    +\min_{K_1,\ldots,K_5}\sum_{s=1}^5 c(K_s).
$$
All minima use allowed sets, with the final five covering every
edge. They exist for the graphs in question. The path calculation
has proved $\sum_D L(G_D)\le2N$.

Let $z(G)$ denote the [expected winding weight](Interlace-Winding.md#computing-the-expectation-locally)
in units of $1/41580$. The local inequality is
$$
                         2z(G)\le632+5L(G).                    \tag{3}
$$
The [complete check](cone_spectrum.py) uses the
[winding coefficient](interlace_winding.py). For each bipartition
of the six non-designated points up to relabeling, take all
nonempty subsets of crossing pairs. Test all 128 choices of $K$
directly. To minimize the last sum, start with cost zero on the
empty edge set. Repeat five times, replacing each state by the
union with the edges inside any allowed $K$, adding $c(K)$ and
retaining the minimum at each union. This computes precisely the
stated minimum, allowing repetitions. The empty graph itself has
both sides' variable terms zero.

| part sizes | graphs tested | maximum $2z-5L$ |
|---|---:|---:|
| $1+5$ | 31 | 580 |
| $2+4$ | 255 | 630 |
| $3+3$ | 511 | 632 |

Run `python3 -B cone_spectrum.py` in this directory.
Finally $\sum_D z(G_D)\ge41580$ by winding, using hypothesis 1.
Sum (3) and use (2) to get the lower bound of (1), completing
the proof.
