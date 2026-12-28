# Two-step equality on the central component excludes a saving

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Central component](Core-Transport.md#the-central-high-component-always-exists) · [Signing costs](Signing-Costs.md#three-is-the-strict-threshold) · [Critical paths](Critical-Patterns.md#comparisons-and-forced-patterns)

Let $m=k+1\ge3$. Sign the $m$-sets of $2m$ points high and low, with opposite signs at complementary sets. Write $d$ for Johnson distance and call the $(m-1)$-sets sites. A fractional saving would give increasing complementary palettes $P$ of total mass $2ms+3$, with mass at least $ks+1$ at every site and at most $ms+1$ at each high. Take $s\ge0$.

**Theorem.** In every fractional saving some opposite-color comparison at distance one or two has strict Hamming slack,
$$
                  |P_X\triangle P_Z|<2s\,d(X,Z)+1.                \tag{1}
$$
More precisely, let $\mathcal H,\mathcal L$ be the complementary high and low components joined by the central edge of the component tree. It is enough to test the following comparisons.

* Mixed edges with high endpoint in $\mathcal H$.
* Opposite-color pairs at distance two with high endpoint in $\mathcal H$ and low endpoint in $\mathcal L$.

Thus if the listed comparisons are all covered by equality price systems, even different systems for different pairs, no fractional saving exists. A distance-two pair can for example be covered by occurring two steps apart on a complementary geodesic changing color three times. Equivalently, for the two high representatives meeting twice, it suffices to join them by a geodesic changing color twice. Complete it by any two-step path to the complement of the start.

## The two local rules

Suppose all the indicated comparisons are tight. Work with one name, writing $f$ for its bit on each set, outside any null exceptions. In particular $f$ increases with inclusion and $f(\bar X)=1-f(X)$.

1. At each selected mixed edge $X,Z$ the face $X\cap Z$ is active exactly when both endpoints are active. Here and below active means $f=1$.
2. Let $X,Y$ be adjacent highs in $\mathcal H$ and suppose a low $Z$ in $\mathcal L$ is adjacent to one but not to the other. Then the same face rule holds on $X,Y$.

Indeed a mixed edge has Hamming length at most $2s+1$ using the lower bounds at the common site and the common site of the complements. At equality the first intersection has exactly the required mass and is the face palette. A step between highs has length at most $2s$ by the high caps and the common site. Again equality forces the face rule. In rule 2 the two-step path from $Z$ through the adjacent endpoint to the other must be tight on both steps since the total distance realizes $4s+1$. These arguments apply simultaneously to all names except a null set.

For a high $X$ call a name common there if active on all its faces $X-x$. Common names have mass at least one. Indeed within $P_X$ the portions missing from the $m$ faces have total mass at most $m(|P_X|-ks-1)$, leaving at least
$$
                      1+(m-1)(ms+1-|P_X|)\ge1.                    \tag{2}
$$
A common name at $X$ is active at $X$ and at every Johnson neighbor of $X$ by inclusion.

## An obstruction that propagates along every low step

For a low $Z\in\mathcal L$ use the array of neighbors
$$
                   D_{a,p}=Z-a+p\qquad (a\in Z,\ p\notin Z).
$$
A row is called isolated if all of its entries are high. We first record two elementary consequences of the rules.

**A missing face in a column forces two isolated rows.** Suppose $D_{b,p},D_{i,p}$, $b\ne i$, are active highs in $\mathcal H$ and their common face $Z-b-i+p$ is inactive. For $q\notin Z+p$ the entry $D_{b,q}$ is adjacent to $D_{b,p}$ and at distance two from $D_{i,p}$. Were it low it would belong to $\mathcal L$ by adjacency to $Z$, so rule 2 would force the common face active. This proves isolation of row $b$ and interchanging the two rows proves isolation of $i$.

**An isolated row transports every face along the row.** Suppose $Z$ is active and $D_{b,p}$ is an active high in $\mathcal H$ in an isolated row. Rule 1 forces $Z-b$ active. Hence every $D_{b,q}$ is active, and all are in $\mathcal H$ by adjacency to $D_{b,p}$. For any $u\in Z-b$ the bit
$$
                             f(Z-b-u+q)                            \tag{3}
$$
is independent of $q\notin Z$. To see this for distinct $p,q$, put $F=Z-b-u+p+q$. If $F$ is low, use rule 1 on both steps from $D_{b,p},D_{b,q}$ to $F$. If $F$ is high, it belongs to $\mathcal H$ and $Z$ distinguishes $F$ from each of those neighbors by distance two versus one. Use rule 2 on both steps. In either case the two bits in (3) equal $f(F)$.

Suppose now $Z$ is active, one whole column $p$ is active, and that column contains two high entries in $\mathcal H$ with a missing common face, in rows $b,i$.

* **Every neighbor of $Z$ is active.** The preceding observations handle the isolated rows. Indeed every high entry in column $p$ is adjacent or equal to $D_{b,p}$, so it is in $\mathcal H$. For a row $u$ that is not isolated, $Z-b-u+p$ must be active. Otherwise rule 1 forbids $D_{u,p}$ low since both $D_{u,p}$ and $D_{b,p}$ are active, and the first observation forbids it high as that would force row $u$ isolated. Now (3) makes $Z-b-u+q$ active for every $q\notin Z$, so $D_{u,q}$ is active by inclusion.
* **The same obstruction occurs at every low neighbor.** Write that neighbor as $Z'=Z-c+q$. The rows $b,i$ are isolated so $c$ differs from both. In the column of $Z'$ indexed by $c$ the entries are $Z$ and $D_{u,q}$ for $u\in Z-c$, all active. Its entries in rows $b,i$ are $D_{b,q},D_{i,q}$, active highs in $\mathcal H$. Their common face $Z-b-i+q$ is inactive by (3) with $u=i$. This is exactly the same configuration at $Z'$.

By connectedness it would follow that every set in $\mathcal L$ and every one of its neighbors were active. But for a central mixed edge $X,Z_0$, the high $X$ is one such neighbor and $\bar X$ belongs to $\mathcal L$. Complementarity forbids activity at both. The obstruction is therefore impossible.

## Passing a common name along the interface

Let $X,Y\in\mathcal H$ be adjacent with a common low neighbor $Z\in\mathcal L$. Take a common name at $X$. It is active at $Y,Z$, and at the site $X\cap Y$. We prove that it is common at $Y$ too.

There are two forms of a Johnson triangle. If $X=K+a$, $Y=K+b$, $Z=K+c$, the remaining faces at $Y$ have form $Y-i$ for $i\in K$. Put $W=K-i+a+b$. It is active by adjacency to $X$. If low, apply rule 1 to $Y,W$. If high, apply rule 2 since $W$ is at distance two from $Z$. Thus the common face $Y-i$ is active.

In the other form write $X=D_{a,p}$ and $Y=D_{b,p}$ in the array at $Z$. The entire column $p$ is active by adjacency or equality to $X$. Rule 1 makes $Y-p$ active. Any remaining missing face at $Y$ would have form $Y-i$ with $i\in Z\setminus\{a,b\}$. The active $D_{i,p}$ cannot be low by rule 1, and if high it belongs to $\mathcal H$ by adjacency to $Y$. The column would therefore contain the impossible obstruction just proved.

It remains to connect the required triangles. The central mixed edges are connected by moves between two such edges in a Johnson triangle. Indeed for any two central edges join the corresponding ends within $\mathcal H$ and $\mathcal L$ to form a closed walk. Every Johnson cycle is a sum of triangles modulo two, as shown in the [component tree proof](Core-Transport.md#the-central-high-component-always-exists). A triangle involves zero or two central edges, in the latter case both in the same component for the triangle moves. Hence the closed walk has even parity in each component. Its only central edges were the two chosen ones, so they lie in the same component.

Start on a central edge $X,Z$ and walk by these moves to its complementary edge $\bar Z,\bar X$. Following the high endpoints, a common name at $X$ passes through every change of high endpoint and is common at $\bar Z$. This contradicts its activity at $Z$. By (2) there is positive mass to which this argument applies, proving the theorem.

## Quantitative version

Put $E(X,Z)=2s\,d(X,Z)+1-|P_X\triangle P_Z|$ on the selected pairs. For each mixed edge the mass of names violating its face rule is at most $E(X,Z)$ by the two common-site lower bounds. For each high edge charged to a distance-two pair, the mass of names violating its face rule is at most half the Hamming slack on that edge. A distance-two pair may use up to four different intermediate highs. In fact the total mass of names violating any of the corresponding high-edge face rules is at most $2E(X,Z)$ by the four separate estimates and the triangle inequality along each path. Thus
$$
        1\le \sum_{\text{selected mixed edges}} E(X,Z)
                    +2\sum_{\text{selected distance-two pairs}} E(X,Z).    \tag{4}
$$
One may instead preselect just one distinguishing pair for each high edge used, or count the individual mixed and high edges once each with factors one and one half respectively. The common-minimum price bound then packs these tests with the corresponding weights.

## Removing the one-step hypothesis

In fact a strict pair of **distance exactly two** must exist. It suffices to test all opposite-color pairs at that distance with high endpoint in $\mathcal H$. Here the low endpoint need not be central. Thus the one- and two-step test above and this one have slightly different supports.

Assume equality on those pairs. Rule 2 still holds with arbitrary low neighbor. Rule 1 now holds for an adjacent high $Y\in\mathcal H$ and low $W$ whenever a two-step path with opposite signs at its ends and central high endpoint uses this step. Call such a mixed edge covered in this section. We will show that these face rules suffice. Every high entry used in the arguments is central because it is equal or adjacent to one already in $\mathcal H$.

### Isolated rows without a mixed-edge hypothesis

Suppose $Z$ is low, $b$ is isolated, and $D_{b,p}$ lies in $\mathcal H$. If the face $Z-b$ is active, all $D_{b,q}$ are active and (3) still holds. Indeed for $F=Z-b-u+p+q$ high the previous argument by rule 2 is unchanged. For $F$ low, choose $r\notin Z$ distinct from $p,q$, possible since $m\ge3$. Then $D_{b,r}$ is adjacent to both $D_{b,p},D_{b,q}$ but at distance two from $F$. Thus both needed mixed edges are covered. In particular if the name is common at one member of this isolated row, it is common at all of them.

### A mixed edge inside the neighborhood of a common name

Suppose $Y$ is high, $W$ low, adjacent to one another, and both adjacent to a high $X\in\mathcal H$ at which the name is common. Then the site $Y\cap W$ is active.

Indeed if that site lies in $X$ we are done. Otherwise, in the array centered at $W$ write $Y=D_{b,p}$ and $X=D_{a,p}$ with $a\ne b$. The only case to consider is that the mixed edge $Y,W$ is not covered. Thus for every $u\in W-b$ and $q\notin W+p$,
$$
             W-u+q\text{ is high},\qquad
             Y-u+q\text{ is low}.                                 \tag{5}
$$
For the first assertion a low $W-u+q$ would give a covered path through $W$ from $Y$. For the second a high $Y-u+q$ would give a covered path through $Y$ from $W$. Row $a$ is therefore isolated. The name is common at every $D_{a,q}$ and so active at every $D_{b,q}$. Fix $q\notin W+p$. If $D_{b,q}$ is low, the path $X,Y,D_{b,q}$ covers the mixed edge between its last two entries. If $D_{b,q}$ is high, take $r\notin W$ different from $p,q$ and use the low $Y-a+r$ from (5), adjacent to $Y$ but at distance two from $D_{b,q}$. Either way the active endpoints $Y,D_{b,q}$ force the site $W-b=Y\cap W$ active.

This replaces every use of rule 1 in passing a common name along the interface, up to the occurrence of the missing face in a column. Indeed every tested mixed edge there has both endpoints adjacent to the high set carrying the common name.

### Propagating the obstruction with only covered edges

Take the configuration at $Z$ from the first proof, where $Z$ and column $p$ are active, and active highs $D_{b,p},D_{i,p}$ have a missing common face. As before rule 2 forces rows $b,i$ isolated. In fact both mixed edges to $Z$ from these entries are covered. To see this take $u\in Z\setminus\{b,i\}$ and $q\notin Z+p$. The set $D_{b,p}-u+q$ has to be high. Otherwise it is a low neighbor of $D_{b,p}$ at distance two from $D_{i,p}$, contradicting the missing face by rule 2. It is at distance two from $Z$, giving the required cover. Interchange $b,i$ for the other edge. Hence $Z-b$ and $Z-i$ are active, and (3) holds in both rows.

For any $u\in Z-b$ examine the site $Z-b-u+p$. If active, use (3) to conclude that every $D_{u,q}$ is active. If inactive, the entry $D_{u,p}$ must be high. Otherwise the mixed edge from $D_{b,p}$ to $D_{u,p}$ is covered via any $D_{b,q}$ with $q\notin Z+p$, a high at distance two from $D_{u,p}$. So $D_{b,p}$ and $D_{u,p}$ are active highs with a missing common face, and the preceding argument gives isolation of row $u$ and activity of $Z-u$. Thus every $D_{u,q}$ is again active.

We have now obtained the two conclusions needed for the propagation. All neighbors of $Z$ are active and the missing face in rows $b,i$ persists in every column by (3). Passing along the low component gives the same contradiction. This proves the distance-two assertion.

For a quantitative version, every tested distance-two comparison has only four middle vertices. On each of the resulting paths only the mixed edge and a possible high-high edge require a face rule. The sum of their error masses along that path is at most the Hamming slack of the distance-two comparison, by the same bounds as in (4). Therefore the sum of all the tested distance-two slacks is at least $1/4$. This bound uses the four different paths separately, without attempting to remove double counting.

## Replacing two-step tightness by conservation of a difference

There is a second, different weakening of the first theorem. It allows rerouting comparisons through other parts of the graph. Write
$$
                   n_i(X)=f(X)-f(X-i)\qquad(i\in X).
$$
For the mixed edges in the first theorem keep rule 1. For highs $X,T$ where $X\in\mathcal H$, $T\in\mathcal H$ and $X\cap T=\{i,j\}$, assume only
$$
                  n_i(X)-n_j(X)=n_i(T)-n_j(T).                     \tag{6}
$$
Then the same contradiction holds. This is weaker than the full two-step equality. To see why that equality implies (6), note that
$$
              f(X)f(T)\le n_i(X)+n_j(T)
$$
by disjointness of $X-i,T-j$. The same holds interchanging $i,j$. The mass of either right side is at most $2s-\tau_X-\tau_T$ where $\tau_X=ms+1-|P_X|$. At distance equality between $X,\bar T$ the product on the left has mass $2s-(\tau_X+\tau_T)/2$. Thus both inequalities are equalities on every name outside a null set. Subtraction gives (6).

Here are all the changes needed in the proof.

* In the lower triangle, if $W=K-i+a+b$ is high it meets $T=\bar Z$ precisely at $a,b$. Since $f(T)=0$, (6) says that the two faces of $W$ toward $X,Y$ have the same bit. The face toward $X$ is active by commonness there, giving the face toward $Y$ as required.
* In the column with the missing face, suppose $D_{b,q}$ were low. Put $T'=\overline{D_{b,q}}$. It meets $D_{b,p}$ only at $p$ and $D_{i,p}$ at $p,b$. We have $n_p(D_{i,p})=0$ because $Z,D_{i,p}$ are active at a mixed edge. We have $n_b(D_{i,p})=1$ by the missing face. Thus the difference on $p,b$ there is $-1$. But $n_p(T')=f(T')$, since $T'-p$ is disjoint from the active set $D_{b,p}$. The difference at $T'$ is nonnegative, contradicting (6). Both highs used in (6) are central because $D_{b,q}$ lies in the same low component as $Z$.
* In the proof of (3), when $F$ is high use (6) for $F$ and $\bar Z$ on the pair $p,q$. Again $\bar Z$ is inactive, so the two faces of $F$ have equal bits. This proves precisely (3), without requiring either bit to equal that of $F$.

These are all uses of rule 2.

For a graph criterion, for each point $i$ take the graph on highs containing it, joining pairs meeting just at $i$. For each pair $i,j$ take the graph on highs containing both, joining pairs meeting in exactly $i,j$. Retain for example only the edges for which the comparison to the opposite of the other high is tight. In the one-point graph the bit $n_i$ is constant on each retained component, by the mixed face identities and disjointness. Indeed for adjacent $X,T$ the common-site test on both sides gives $n_i(X)=f(X)f(T)=n_i(T)$. Conversely equality of the two missing bits suffices for the face rules at this mixed edge, since a name on $X$ and $\bar T$ has $n_i(T)=0$ and hence lies on $X-i$. In the two-point graph the difference in (6) is constant on each retained component.

Thus for either graph it is enough that the two ends of each required comparison be **connected** on retained edges. Connections may leave the central components. In particular, preserving the connected components of all the original one- and two-point graphs suffices. After deleting the fixed points these are disjointness graphs on $m-1$ sets of $2m-1$ points and $m-2$ sets of $2m-2$ points, respectively. For the latter graph it suffices to preserve the connections required within $\mathcal H$. Further connections can be certified by linear combinations of the same equations over any field. Even in characteristic two, the two readings on a required pair cannot be $1$ and $-1$ by disjointness of opposite faces, as in [the binary argument](Pair-Gradient.md#a-binary-span-suffices).

## Charging a system of conservation equations

The last argument gives a quantitative test. It uses only opposite
comparisons, and all weights in the test act on the **same** array
of missing directions. Take an unordered pair of high sets $X,T$
meeting in one or two points, and put $d=|X\cap T|$. Write
$$
  E_e=2sd+1-|P_X\triangle P_{\bar T}|,\quad
  \rho_A=|P_A|-(ks+1)\quad (|A|=k),\qquad
  \tau_X=ms+1-|P_X|.
$$
The slack is independent of which high set comes first. Write
$\ell_e(n)$ for $n_i(X)-n_i(T)$ if the meeting is at $i$, or
the left side less the right side in (6) if it is at $i,j$.
For each name use its actual array $n=n(f)$. Define
$$
       \varepsilon_e=E_e-(d-1)(\tau_X+\tau_T)
                    -\sum_{i\in X\cap T}(\rho_{X-i}+\rho_{T-i}).
$$
Then
$$
                  \varepsilon_e\ \ge\ \int |\ell_e(n(f))|\,df .             \tag{7}
$$
Integration denotes the sum against name masses. For one meeting
point there is equality. In that case
$n_i(X),n_i(T)$ are both one if $f(X)=f(T)=1$ by disjointness,
and at least one is zero otherwise. Thus the absolute difference
is $n_i(X)+n_i(T)-2f(X)f(T)$. With two meeting points take the
two nonnegative quantities
$$
          n_i(X)+n_j(T)-f(X)f(T),\qquad
          n_j(X)+n_i(T)-f(X)f(T).
$$
Their difference is $\ell_e$ and their sum bounds its absolute
value. In both cases the stated expression follows by substituting
$$
 \int n_i(X)\,df=s-\tau_X-\rho_{X-i},\qquad
 2|P_X\cap P_T|=2sd-\tau_X-\tau_T-E_e .
$$

Let $\mathcal R$ consist of the one-point equations with at least
one high in $\mathcal H$ and the two-point equations with both highs
in $\mathcal H$. Fix any field, including the binary field.
Give nonnegative weights $w_e$ to any available equations, even
outside $\mathcal R$. Suppose that after deleting any set of
equations of weight less than one, the remaining rows still span
$\mathcal R$ over this field. Then
$$
                        \sum_e w_e \varepsilon_e\ge1 .                       \tag{8}
$$
Indeed choose a central mixed edge and its high endpoint $X_0$.
For every name common at $X_0$, the preceding propagation proves
that some required equation fails. Its nonzero integer value is
$\pm1$ by disjointness and remains nonzero in the field. Thus the available
equations failing on this name have total weight at least one, since
deleting them prevents the span condition. Integrate over the common
names, of mass at least one, and apply (7).

For example one may require, in each of the one-point and two-point
graphs above, that every cut separating a required pair have capacity
at least one. This implies the span condition by summing the rows
along paths surviving each deletion. The capacity is **not** divided
by the number of pairs that need that connection. Combinations
between different points and pairs are also allowed by (8).

### Adding the bound to an arbitrary price system

Use any nonnegative comparisons of middle pairs with shortest
Johnson paths, all point payments equal to the minimum $R$ among
antipodal signings. Use $W$ for the price of the target along the
paths. Give each one- or two-point equation capacity equal to the
total weight of comparison segments from $X$ to $\bar T$ or their
equivalents by reversal and complementation. Use disjoint segments
on any one path, allowing common endpoints. For these segments
every shortest path changes the target exactly once.

The sum of Hamming slacks on the selected segments, with those
capacities, is at most $W-3R$. Indeed subdividing at the segment
endpoints leaves the point payments unchanged and cannot decrease
any antipodal endpoint payment. The weighted number of exchanges
is $mR$ by adding all point payments and dividing by two. Thus the
weighted upper bound from the individual steps is $2msR+W$, and
the total payment of the names is at least $(2ms+3)R$. The slack
on all remaining pieces is nonnegative.

Consequently if the capacities dominate $u w_e$ in (8), then
$$
                           W\ge 3R+u .                             \tag{9}
$$
In particular a positive allowance can improve the price-three
threshold. At equality $W=3R$ it suffices that the positive comparisons
over any collection of such systems span the required rows. Indeed
there are finitely many rows, so we can add a finite subcollection
and take a positive $u$.
