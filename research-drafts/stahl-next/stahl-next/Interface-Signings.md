# The graph of changing edges and a triangle weighting

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Signing costs](Signing-Costs.md) · [The component tree](Core-Transport.md#the-central-high-component-always-exists) · [Harmonic signings](Harmonic-Signings.md#exact-top-level)

Use the full undirected Johnson graph on the $m$-sets of $n=2m$ points. Edge sums count both complementary copies. A sign is antipodal if it changes at complements. Write $\delta_f$ for the edge indicator of changes of $f$, and $\tau(h)$ for the minimum price of an antipodal target $h$ under nonnegative weights making all point signs minimum antipodal cuts of price one.

## There is one antipodal component of changing edges

Make a graph on the edges changing $h$, joining two if they lie in a common Johnson triangle. Each changing edge $e=XY$ has degree
$$
                             d=2m-2 .
$$
Indeed for each common neighbor $Z$ exactly one of $XZ,YZ$ changes, and a Johnson edge has $2m-2$ common neighbors. Write the two endpoints as $A+p,A+q$ with $|A|=m-1$, and let $B$ be the $m-1$ points outside their union. The third vertices are $A+i$ for $i\in B$ and $(A-i)+p+q$ for $i\in A$.

**Exactly one connected component $\Gamma$ is invariant under complementation.** Its edge set in the original Johnson graph is precisely the set of changes of an antipodal sign $g$. Both color classes of $g$ are connected, and on the endpoints of these changes one can take $g=h$.

Indeed any component $C$ meets every Johnson triangle in zero or two edges. The [triangle generation of the cycle space](Core-Transport.md#the-central-high-component-always-exists) shows that $C$ is a cut, with bit label given by parity along paths from one fixed vertex. If $C$ is invariant, its label is either even or antipodal. A non-invariant pair $C,\bar C$ contributes the cut of an even label by adding the label and its complemented copy modulo two. Adding all the labels gives $h$ in bits up to reversal. Thus some invariant component has antipodal label $g$. On every other component $g$ is constant on all endpoints, by connectedness through triangles. That component cannot be invariant. On $\Gamma$ the bits of $g$ and $h$ differ by a constant at all endpoints, by the same argument. Finally consecutive triangles joining changing edges connect the high endpoints by ordinary high edges or equality, and similarly for the low endpoints. Every monochromatic component of $g$ touches a changing edge. This proves the assertions.

## A local test with exact point payments

Write $\Delta$ for the ordinary unnormalized graph Laplacian of $\Gamma$. Suppose $q\ge0$ on its vertices is nonzero and
$$
                          \Delta q\le 2q .                           \tag{1}
$$
For every antipodal sign $f$ put
$$
             S_f=\{XY\in\Gamma:f(X)=f(Y)\}.
$$
Write $b_S(e)$ for the number of neighbors of $e$ in $\Gamma$ outside $S$.

**Theorem.** Suppose
$$
         \sum_{e\in S_f} q_e\big(b_{S_f}(e)-1\big)\ge0
                         \quad\text{for every antipodal } f.       \tag{2}
$$
Then $\tau(h)=1$. A sufficient condition for (2) is
$$
     \sum_{e\in U} q_e b_U(e)\ge q(U)
       \quad\text{whenever }U\cap\bar U=\varnothing
             \text{ and no edge joins }U\text{ to }\bar U.          \tag{3}
$$
For example with $q$ constant it suffices that every such $U$ have at least $|U|$ boundary edges. The criterion uses just the central component and permits arbitrary changes of the signing away from its incident triangles, preserving antipodality.

To prove it define a symmetric operator on all Johnson edges by
$$
 (Mv)(XY)=v(XY)+\frac12\sum_{Z\sim X,Y}
               \big(v(XZ)+v(YZ)-v(XY)\big).                       \tag{4}
$$
The off-diagonal terms are one half on edge pairs in a triangle. For any sign $f$,
$$
 (M\delta_f)(XY)=
 \begin{cases}
 1 & f(X)\ne f(Y),\\
 \#\{Z\sim X,Y:f(Z)\ne f(X)\} & f(X)=f(Y).
 \end{cases}                                                       \tag{5}
$$
In particular $M\delta_i=\mathbf1$ for every point sign. If the point does not move, exactly one third vertex changes it, from the two lists of common neighbors.

Extend $q$ by zero and use the weights $w=Mq$. Off $\Gamma$ they are nonnegative. At $e\in\Gamma$ they are $q_e-\frac12\Delta q(e)$, nonnegative by (1). Symmetry and (5) show that $h$ and every point sign pay exactly $R=\sum_e q_e$. The only other edges with possible positive weight are same-color edges in triangles meeting $\Gamma$. For $e\in S_f$, the count in the second line of (5) is precisely $b_{S_f}(e)$, since in each triangle through $e$ the neighboring vertex of $\Gamma$ is one of the two other edges. Thus
$$
                 w\cdot\delta_f-R=\sum_{e\in S_f}q_e(b_{S_f}(e)-1).
$$
This proves the theorem, combining complementary copies and dividing by $R$. For (3), the set $S_f$ splits into $U$ with both ends positive and its negative copy with both ends negative. They have no adjacent pair since adjacent edges have a common endpoint. Sum (3) on these two sets.

### The uniform version and reciprocity

The choice $q=1$ on all changes of any antipodal reference $a$ uses weight one on changes. On agreements it uses the number of opposite third vertices. Let $D_a$ count its changes and set
$$
                K(a,f)=\delta_a^\top M\delta_f=K(f,a).
$$
This number counts the edges on which both change, plus the triangles on which both change and their changing pairs are different. In fact a triangle in the latter class has exactly one edge changing $a$ and agreeing in $f$, and its third vertex is opposite in $f$. This proves the count by (5).

If $K(a,f)\ge D_a$ for every antipodal $f$, then
$$
                         \tau(h)\le K(a,h)/D_a                      \tag{6}
$$
for **every** target $h$. In particular if all changes of $a$ are changes of $h$, then $K(a,h)=D_a$. For the central $g$ the weights are the uniform version of the theorem. A noncentral component paired with its complement can spoil the test on all changes of $h$. Indeed $g$ pays zero on that entire part, including the same-color edges furnished by its triangles.

## Odd real functions on the interface

The uniform criterion (3) follows if the least Laplacian eigenvalue on odd functions of $\Gamma$ is at least one. Apply it to $\mathbf1_U-\mathbf1_{\bar U}$, whose edge energy and squared norm are twice the boundary and twice the size. There is an exact obstruction to this spectral route.

For an active lower clique $A$ of size $m-1$ write
$$
         r_A=\#\{p\notin A:h(A+p)=+1\}.
$$
Here active means that the clique contains an edge of $\Gamma$. All its changing edges then belong to $\Gamma$, since the line graph of its complete bipartite cut is connected. For $e$ with the notation at the start, order $p,q$ so that $A+p$ is positive and $A+q$ negative. Its complement has positive endpoint $B+p$ and negative endpoint $B+q$.

If the odd eigenvalue bound holds then
$$
                         r_A=r_B                                  \tag{7}
$$
at every such $e$. Hence $r_A$ is constant on the active cliques. In fact any triangle joining vertices of $\Gamma$ lies in either a lower or an upper clique, so the two vertices have the same $A$ or the same $B$. Complementation identifies upper cliques with lower ones.

For the proof put $z_i(e)=[i\in A]-[i\in B]$. These are odd functions. Wherever nonzero one has $(\Delta z_i)(e)=z_i(e)$, since exactly one neighbor turns the corresponding entry into zero and all the others preserve it. Consequently every $z_i$ has zero quadratic form for $\Delta-I$, and positive semidefiniteness on odd functions forces $(\Delta-I)z_i=0$ everywhere. At index $p$ there are $r_A-1$ neighbors giving value $-1$, from the lower clique, and $r_B-1$ giving value $+1$, from the upper clique. This proves (7). In contrast, (2) needs only the particular sign cuts. For example it holds with uniform weights on changes at $m=3$ for the signing with high triples those omitting point 1, except for reversing $123,456$. Here $r_{12}=1$ and $r_{56}=2$ on the changing edge $123,124$. The following finite check uses full copies of the edges. It checks all $512$ antipodal signings up to reversal. By the observation after (6), feasibility on all changes also proves there is no noncentral component in this example.

~~~python
from itertools import combinations, product
V = list(combinations(range(1, 7), 3))
E = [(i,j) for i,j in combinations(range(20), 2) if len(set(V[i]) & set(V[j])) == 2]
adj = {i: {j for j in range(20) if (min(i,j), max(i,j)) in E} for i in range(20)}
def lift(t):
    return t + tuple(1-u for u in t[::-1])
h = lift((1,) + (0,)*9)
w = [1 if h[i] != h[j] else sum(h[t] != h[i] for t in adj[i] & adj[j]) for i,j in E]
def price(f):
    return sum(v for (i,j),v in zip(E,w) if f[i] != f[j])
assert min(price(lift((1,)+t)) for t in product(range(2), repeat=9)) == price(h) == 36
~~~

There is also a direct obstruction for any purported [dual metric](Signing-Costs.md#three-is-the-strict-threshold) of excess $t$. Let the signs $f$ have masses $u_f$ summing to $Z=2ms+t$, with Hamming costs $D(X,Y)\le 2s+\delta_h(X,Y)$ on every Johnson edge. At $e=XY\in\Gamma$ put
$$
               G(e)_f=\tfrac12\sqrt{u_f}\,(f(X)+f(Y)).
$$
Then $G$ is odd, and
$$
           \|G(e)\|^2=Z-D(X,Y)\ge (2m-2)s+t-1,\qquad
           \|G(e)-G(e')\|^2\le 2s \quad(e\sim e').
$$
The second assertion uses the third, agreeing edge. Thus for $t>1$ these vectors violate the stated spectral bound. More particularly no coordinate of $G$ goes directly between nonzero opposite values on an edge.

## Rigidity of a regular component

Assume (7), and put $r=r_A$, $c=m+1-r$ on the whole component. Let $a=\min(r,c)$, $b=\max(r,c)$ and $u=\gcd(r,c)$.

**Theorem.** If
$$
                            u(a-1)< b,                              \tag{8}
$$
the component is exactly the central interface of a threshold on a set of $2r-1$ points. There is a one-change geodesic for $h$, so $\tau(h)=1$. The conclusion also holds without either (7) or (8) if at every incident vertex the matrix of incident changes in $\Gamma$ is a complete rectangle on its nonempty rows and columns.

For example (8) holds if $m+1$ is prime, or more generally when $r$ and $c$ are coprime, or when $a^2<m+1$. This assertion always assumes (7). No color rule is required on the other components.

For the proof take an incident high $X$. Mark the cells $i\in X,j\notin X$ for which $X,X-i+j$ is an edge of $\Gamma$, and let $I,J$ be the nonempty rows and columns. Every such row has $c$ marks by its active lower clique. Every such column has $r$ marks by complementing the upper clique. Therefore
$$
                   |I|=\kappa r,\qquad |J|=\kappa c,
     \qquad 1\le\kappa\le m/b=1+(a-1)/b.
$$
The number $u\kappa$ is integral. Under (8) this forces $\kappa=1$, giving the complete rectangle $I\times J$. At low vertices the same holds with $r,c$ interchanged. For the assertion assuming only rectangles, let an incident high vertex $X$ have $|I|=R,|J|=C$. At any low neighbor $Y=X-i+j$ along a change, the row of $j$ consists exactly of $(X^c\setminus J)\cup\{i\}$, by inspecting the shared lower clique. The column of $i$ consists exactly of $(X\setminus I)\cup\{j\}$ by the upper clique. The rectangle at $Y$ then has sizes $m+1-R,m+1-C$. The same rule holds on returning to the high color, so all incident high vertices have the same sizes $R,C$ by connectivity. Complementing $X$ also gives low sizes $C,R$. Thus $R+C=m+1$, and every active lower clique has $r=R$ as required.

At a high $X$ set $S=I\cup(X^c\setminus J)$, of size $2r-1$. The low neighbor $Y=X-i+j$, $i\in I,j\in J$, has nonempty rows $(X\setminus I)\cup\{j\}$ and columns $(X^c\setminus J)\cup\{i\}$. Indeed all these entries are forced by the common upper and lower cliques, and the sizes exhaust the rows and columns there. Thus at the low vertex the same $S$ is given by its inactive rows and active columns. Each adjacency preserves $S$, so the whole connected component uses this one set.

All edges from level $|X\cap S|=r$ to level $r-1$ are now present in the component. To see this, on the first level one can swap the choice inside $S$ while restoring the other block by going to the second level and back. One can likewise swap the choice in the other block while restoring $S$. These operations connect every pattern on the first level and all vertices of the second level are adjacent to it. Conversely all incident edges have the indicated form by the rectangles. This proves the description. Pair the points of $S$ except one internally, and likewise in its complement. Start by splitting every pair with the extra point in $S$ selected. Swap all the internal pairs, then exchange the two extra points. The first part stays in the high level and the last step reaches the complement, proving the claim.

## A spectral test one level down

Assume (7). Make an ordinary graph $R$ on active lower cliques, joining $A,B$ when the two points left over give opposite signs upon extending $A$. Each vertex has degree $rc$. Indeed these pairs are exactly the $r$ positive choices times the $c$ negative choices, and $B$ determines the pair. Let $\theta$ be the lowest eigenvalue of normalized adjacency of $R$.

The least odd Laplacian eigenvalue on $\Gamma$ is at least
$$
                             a(1+\theta).
$$
Thus $\theta\ge-1+1/a$ suffices for $\tau(h)=1$.

To see this, use uniform probabilities on the vertices of $\Gamma$, identified with directed edges $(A,B)$ of $R$. Complementation reverses direction. At fixed $A$, adjacency in $\Gamma$ is the product of complete graphs on the $r$ and $c$ choices, since one may change either of the two extra points while retaining its sign. There is the corresponding product at fixed $B$, and these two types partition the edges. On either product the unnormalized gap is at least $a$. For an odd real function $F(A,B)$ let $U(A)=\mathbb E[F\mid A]$. Then $\mathbb E[F\mid B]=-U(B)$. Its energy for $\Delta$ is at least
$$
             2a(\|F\|_2^2-\|U\|_2^2).
$$
But
$$
  4\|U\|_2^4=\langle F,U(A)-U(B)\rangle^2
         \le 2(1-\theta)\|F\|_2^2\|U\|_2^2,
$$
which gives the bound. In particular this bottom eigenvalue criterion is distinct from merely knowing the two color classes are connected.

## An exact test by two lists at each active clique

No regularity is needed for this version of (2) with uniform $q$. At each active $A$ form two lists of high representatives
$$
   P_A=\{A+p:h(A+p)=+1\},\qquad
   Q_A=\{\overline{A+q}:h(A+q)=-1\}.
$$
Write $r=|P_A|,c=|Q_A|$ locally. For signs $v$ on the incident high vertices let $a_A,b_A$ be their respective means and $V_A,W_A$ their respective variances. The uniform criterion (2) is precisely
$$
 \sum_A rc(a_A-b_A)^2
      \le \sum_A rc\big((2r-1)V_A+(2c-1)W_A\big)                  \tag{9}
$$
for all such $v$. Indeed set the sign at a complementary low vertex to minus the high reading, allowing any values on the other complementary pairs. In the lower clique, the number of changes of the new sign on same-color edges of each list is $r^2 V_A/4$ or $c^2 W_A/4$. Each is weighted by the opposite list size for the corresponding third vertices. The upper-clique contributions duplicate these by complementation. On the changing edges of the original signing the payment saved is $rc(1-a_A b_A)/2$. Subtracting this gives one quarter of the difference between the right and left sides of (9), as asserted. All choices of the incident signs extend antipodally.

## Finite checks

[The six-point replay](interface_check.py) enumerates all 512
antipodal signings up to reversal as targets, and again as test
signings. It reconstructs the central interface and verifies the
triangle cost identity for all 262,144 ordered pairs. Uniform
$q$ on the central interface works in 242 of the 512 targets.
This particular weight choice can therefore fail even though
one-change geodesics exist at this size. The same replay checks
[transport through two steps](Two-Step-Transport.md) on all
2,646 increasing self-dual functions, and checks the
[binary site equations](Pair-Gradient.md#a-binary-span-suffices)
independently after saturation.
