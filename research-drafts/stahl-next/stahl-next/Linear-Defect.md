# Linear defect with every site available

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Starting set and terminal weights](Rooted-Crossings.md#many-exchange-paths-from-the-same-root) ·
[Subdivided stars](Subdivided-Stars.md#one-ray-with-arbitrarily-large-defect) ·
[The price test](Balanced-Row-Graphs.md#the-price-test)

## The theorem

For **every width $h\ge3$**, let $k=h l$, $l\ge10{,}000$, and
$n=2k+h$. There is a list of low rows on $n$ points consisting of
**every $k$-set** and some $(k+h-1)$-sets, on which the least
integral defect at strict price satisfies
$$
                    l/10{,}000\ \le\ d_{\min}\ \le\ l+1 .         \tag{1}
$$
In fact the upper certificate has the optimal ratio $k$. Thus the
minimum grows linearly in the rank at each fixed width. The constants
in the lower bound are chosen for convenience. The
[extension to all ranks](#all-sufficiently-large-ranks-without-the-divisibility-condition)
gives the same bounds with $l=\lceil k/h\rceil\ge10{,}001$.

Integral defect here uses nonnegative integer weights on the list.
Every point star must have maximum intersecting weight $a$, and for
total weight $2a+d$ the strict price is $a>(k-1)d$. One can equally
allow graphs with repeated labels and omitted disjointness edges.
Adding all those edges and merging identical rows preserves the
point maxima. An arbitrary common rescaling of fractional weights
would not measure the size of an integral proof.

The larger rows in (1) are complements of specified high $(k+1)$-sets.
These prescriptions extend to a complementary cut, since $h\ge3$.
The conclusion concerns the list. A full cut supplies additional
rows of other sizes or additional rows of the same size. Proving
unbounded defect even with those additional rows is a different
question.

### Why adding all sites matters

In the sorted orders of the [earlier examples](rooted_crossings.py)
one extra site already gives defect one. Use the notation of
[the width-three construction](Rooted-Crossings.md#the-sharp-change-at-three-spare-points),
with step-two windows, $s=2l+1$ and terminal indices modulo $s$.
Write $H_{i,t}$ for the union at step $t$ on arm $i$.
On arm zero the penultimate departure is $x_{2l-1}$, the last
departure is $x_1$ and the last arrival is the sole auxiliary
exterior point of $B_0$. Hence
$$
       H_{0,l}-x_1=(B_0\setminus\{\text{auxiliary point}\})
                                  \cup\{x_{2l-1}\}.
$$
This site is disjoint from $B_{2l}$. Follow arm zero back to the
root using the first $l$ high unions, then arm $2l$ to its terminal.
Use the displayed site as the new first site. Its next site is the input to step $l$ on arm zero,
so the exchange removes that step's arrival and inserts $x_1$.
There are $k$ exchanges between disjoint sites in either parity,
giving a shortest path. Its $k+1$ sites and $k$ high complements
give a cycle of length $2k+1$ with point loads $k$, by counting each
site after a step with the complement of that step's union.
This survives padding the ground set. We will need control of *all*
choices of sites, including the ones omitted in the original fan.

## A family with two distinguished points per block

Use $s=2l+1$ disjoint blocks of $h$ points each. In this paper
the windows are in **ordinary cyclic order** on $\mathbb Z/s$.
Put
$$
        E_i=\{i,i+1,\ldots,i+l-1\},\qquad
        B_i=\bigcup_{j\in E_i}\mathrm{block}_j .
$$
Disjointness on the $B_i$ is an odd cycle with steps $\pm l$.
Let $X$ consist of
$$
         \lfloor (j+1)k/s\rfloor-\lfloor jk/s\rfloor
$$
points of block $j$. Use indices $0,\ldots,s-1$ here. Call points
of $X$ root points and all others exterior. Each block has both
types. Distinguish one root point $x_j$ and one exterior point $y_j$
in it. Call these two the guards of that block. Every interval of
blocks has root count within one of its length times $k/s$, by the
telescoping formula, also for wrapped intervals.

On arm $i$ exchange the points of $X\setminus B_i$ in some order for
the points of $B_i\setminus X$ in some order. There are
$r_i=k-|X\cap B_i|$ exchanges, $k/2-1\le r_i\le k/2+h$.
Let $S_{i,u}$ be the site reached at step $u$, starting at
$S_{i,0}=X$, and put
$$
       H_{i,u}=S_{i,u-1}\cup S_{i,u},\qquad
       O_{i,u}=N\setminus H_{i,u}\qquad (1\le u\le r_i).
$$
Use every site and just these $O$ rows. Each terminal has weight
one for the fan test. Every root point is in $l$ terminals, the
independence number of the terminal cycle. Thus the
[fan inequality](Rooted-Crossings.md#many-exchange-paths-from-the-same-root)
gives an integral certificate of defect $l+1$ and load $k(l+1)$.
Explicitly use $l+1$ copies of $X$ and one copy of each output
$S_{i,u}$ and $O_{i,u}$, adding multiplicities. This works for all
orders. The lower bound uses the next choice of orders.

### Separating the middle of every arm

Put $T=\lfloor k/100\rfloor$. Choose all the orders with the
following properties.

1. No guard moves in the first or last $3T$ steps on an arm.
2. The final departure $a_i$ is a nonguard root point in *both*
   terminals disjoint from $B_i$. All exterior points of the first
   and last blocks of $E_i$ have arrived before the last $3T$ steps.
3. Whenever $T/2\le u\le r_i-T/2$ and $j\ne i$, at every step $v$
   of arm $j$ we have
   $$
                |H_{i,u}\mathbin\triangle H_{j,v}|>T/20 .         \tag{2}
   $$

Indeed the two terminals disjoint from $B_i$ share $l-1$ consecutive
blocks outside $E_i$, containing more than $l-1$ root points by
the interval count. This permits $a_i$. The numbers of nonguard
departures and arrivals are respectively $r_i-l-1$ and $r_i-l$,
more than $6T+2h$. Thus we can place the moving guards away from
the first and last $3T$ steps, and choose any remaining departure
order with $a_i$ last.

Here is a deterministic construction of the arrival orders. Partition
the cyclic list of blocks into eight consecutive intervals of lengths
$\lfloor s/8\rfloor$ or $\lceil s/8\rceil$. Each has at least
$$
          \lfloor s/8\rfloor(h/2-1)-1>2p,\qquad p=\lfloor T/2\rfloor
$$
nonguard exterior points by the interval count. Take its first
$2p$ such points in block order, fixing an order also within each
block, and pair them consecutively. For each $i$ choose one entire
interval inside $E_i$ avoiding its two boundary blocks. This is
possible since $l-2>2\lceil s/8\rceil$.

Give the arms binary words of length $p$ at pairwise Hamming
distance greater than $T/20$. For clarity, a greedy choice works.
The forbidden ball of radius $L=\lfloor T/20\rfloor$ has size at
most $(ep/L)^L<2^{3p/5}$ since $L\le p/8$. Also $s<2^{2p/5}$
since $T\ge300$ and $k\le101T$. One can choose each word one bit
at a time, always minimizing the number of forbidden completions,
counted with multiplicity over earlier words. Each count is a sum
of binomial tails. Its ratio to all completions never increases
and starts below one, so the process finishes with an allowed word.

On arm $i$ use the word to take one point of each pair in its
chosen interval as the first $p$ arrivals, keeping the opposite
members for the last $p$ arrivals. List all other nonguard arrivals
in the cyclic order starting at the first block of $E_i$, using the
same within-block order as for the pairs. Move the final block of
$E_i$ to the front so both boundary blocks are early. Insert the
$l$ exterior guards
after $3T$ nonguard arrivals, including the first $p$ in the count.
This respects the required end conditions.

At every depth in (2), the arm has exactly the chosen point of each
of its pairs. Another arm using the same interval, at *any* depth,
differs on at least one point of every pair at which the words
differ. For an arm using a different interval its arrivals among
these $2p$ points are a union of at most two intervals in their
order. Indeed they come from its initial boundary block and a
prefix of its remaining cyclic list. The latter meets the given
interval in at most one piece since the two lengths sum to less
than $s$. Thus at most four pairs are split, and on the others
there is at least one difference per pair. Since $p-4>T/20$ this
proves (2).

## The cost of using sites outside the shadows

Suppose contrariwise that an integral certificate exists with
$0<d<l/10{,}000$. Write $B$ for the total weight of sites and $C$
for that of the $O$ rows. They have sizes $k$ and $k+h-1$. All
the $O$ rows intersect one another. Put $\alpha=a-C\ge0$.
Summing point incidences gives
$$
 kB+(k+h-1)C=(2k+h)a,\quad
 a=kd-(h-1)\alpha,\quad
 B=a+d+\alpha,\quad d>(h-1)\alpha .                              \tag{3}
$$
The same calculation before imposing strictness gives positive
defect on any nonempty component of the disjointness graph of the
positive weights. Every point star must be maximum separately on
each component, since optima add. Thus we may take the positive
support connected by keeping a component with strict price. It
contains some $O$ row since otherwise $a=kd/h$ by (3).

Call a site in the shadow if it lies in some $H_{i,u}$, irrespective
of the weights used. All other sites meet every $O$ row. Let $B_0$
be their total weight and $z(p)$ their weight on point $p$. Since
they can be added at $p$ to the entire family of $O$ rows,
$$
     z(p)\le\alpha,\qquad k B_0=\sum_p z(p)\le n\alpha,\qquad
                 B_0\le 2\alpha .                                 \tag{4}
$$
The last step uses integrality and $\alpha/l<1$. In particular
$hB_0\le3d$ and $B_0<d$.

## Two separating sites on each arm

For any site $S$ use the counts
$$
              y(S)=|S\setminus X|,\qquad
              \rho(S)=\min(y(S),k-y(S)).
$$
Sites contained in $H_{i,u}$ have $y=u$ or $u-1$. Disjoint sites
satisfy $k\le y(S)+y(S')\le k+h$ and hence their $\rho$ values
differ by at most $h$. A path of $e$ disjointness edges on sites
has endpoints at symmetric difference at most $he$ for even $e$,
and at that distance from being complements for odd $e$, by
complementing alternate labels.

Choose two integer depths
$$
          T\le u_0\le 2T,\qquad
          \lfloor k/2\rfloor-2T\le u_1\le\lfloor k/2\rfloor-T
$$
each at distance more than $h+2$ from $\rho(S)$ for every
positive-weight site outside the shadow. Each such site excludes at
most $2h+5$ choices and $(2h+5)B_0\le12d<T$.
At these depths put
$$
                U_i=S_{i,u_0},\qquad V_i=S_{i,u_1}.
$$
Include these sites with weight zero if necessary. They are
distinct by (2) and the depth counts, and pairwise intersect since
their $y$ values are below $k/2$.

After specifying the bits of all these sites, the optimization
splits into a part at the start, a part at the terminals and
**one separate interior for each arm**. Here are details verifying
the separation on the full disjointness graph.

* An $O_{i,u}$ can only conflict with sites in $H_{i,u}$. Separate
  these upper sets into the three ranges $u\le u_0$,
  $u_0<u\le u_1$, and $u>u_1$. Within an arm two distinct upper
  sets have a common site only at consecutive depths and it is
  exactly the intermediate site. Across arms (2) forbids a common
  site involving the middle range. The first and last ranges have
  disjoint depth ranges even allowing the difference of one.
  Thus a shadow site belongs to just one part unless it is one of
  the specified sites. Each specified site connects only the two
  incident ranges of its own arm.
* A specified site is disjoint from no shadow site, since its $y$
  value is at most $u_1$ and every shadow site has $y\le k/2+h$.
  It has no edge to a supported site outside the shadow by the
  choice of depths. More generally a shadow site in the three
  respective ranges has $\rho\le u_0$, $u_0\le\rho\le u_1$,
  or $\rho\ge u_1$. In the last case use $r_i\le k/2+h$.
  A path through supported sites outside the shadow cannot bridge
  two of these ranges by the two avoided intervals for $\rho$.
  Direct site disjointness can occur between shadow sites only
  in the last range by the same $y$ bound.
* If a path between two interior shadow sites has only sites outside
  the shadow internally, take it simple, of length $e\le B_0+1$.
  Its length must be even. Indeed an odd length would require
  the second site's exterior count to be within $he$ of
  $k+h-y(S)$, where $S$ is the first site. This exceeds the
  allowed range since $h(B_0+1)+2<T/20$. Thus the two containing
  upper sets are at symmetric difference at most $he+2<T/20$.
  They must be on the same arm by (2).

Every component of sites outside the shadow in the positive
support is attached to a shadow site by connectedness. The above
arguments place it in just one of the parts. In the first and
interior parts the graphs including their incident specified sites
are bipartite. Take all shadow sites on side $P$, all $O$ rows on
side $Q$. Sites outside the shadow in these parts have $\rho<u_1$.
Put them on $P$ for $y<k/2$ and on $Q$ for $y>k/2$. This works
because $k\le y(S)+y(S')\le k+h$ on disjoint sites and the two
ranges are separated from $k/2$ by at least $T$.

## Four conditional values and the guard equations

Let $\xi_i,\zeta_i$ be the chosen bits of $U_i,V_i$. Including
the weights of the specified sites in their respective end parts,
write the conditional maximum as
$$
           L(\xi)+R(\zeta)+\sum_i A_i(\xi_i,\zeta_i).
$$
Indeed once these bits are set, the optimum is a sum over the
parts just described, and every choice of the bits is permitted.
Each interior contributes just four values, written uniquely as
$$
             A_i(x,y)=K_i+p_i x+q_i y+c_i xy .
$$

At $U_i$ every root guard occurs and no exterior guard occurs.
At $V_i$ the two guards of block $j$ both have bit
$b_i(j)=[j\in E_i]$, since all exchanges of guards on the arm
have already occurred. Apply optimality of the two stars of
$x_j,y_j$. Their $\zeta$ vectors are identical. Their $\xi$ vectors
are respectively all ones and all zeros. Subtraction gives for
**every** block $j$
$$
  0=L(\mathbf1)-L(\mathbf0)+\sum_i p_i+\sum_{i:j\in E_i} c_i .     \tag{5}
$$
Thus all consecutive length-$l$ sums of $c_i$ are equal. Subtract
successive windows and use $\gcd(l,2l+1)=1$ to see all $c_i$ are
the same. This step uses optimality on the entire list. A site
outside the shadow may contain either guard and either end part
may have arbitrarily complicated interactions.

### A general identity for two specified sites

For one interior let $w_v$ be its internal weights and $D_v$ its
row labels. Put $D=k-|U_i\cap V_i|=u_1-u_0$. Each point star must
attain the conditional maximum on this interior, since improving
it with both end bits fixed would improve the whole star. Summing
over the points gives
$$
\begin{aligned}
 \sum_v |D_v|w_v
    &=nK_i+k(p_i+q_i)+(k-D)c_i\\
    &=(n-k)A_i(0,0)+kA_i(1,1)-D c_i .                             \tag{6}
\end{aligned}
$$
By the bipartition with both specified sites on side $P$,
$A_i(0,0)\ge w(Q)$ and $A_i(1,1)\ge w(P)$, counting internal
vertices only. All $P$ labels have size $k$. Consequently
$$
            D c_i\ \ge\ \sum_{v\in Q}(n-k-|D_v|)w_v .              \tag{7}
$$
The factors on the right are one for an $O$ row and $h$ for a site.
In particular any interior containing an $O$ row of positive weight
has strictly positive interaction. This argument works for any
such two specified sites and bipartite part, of any shape.

### Nonzero interaction would cost too many rows

If $c_i\ne0$, there must be a path of positive internal vertices
between the two specified sites in this part. Otherwise the
optimization separates into a sum of two single-bit functions
and a constant, giving $c_i=0$. Take such a path simple. Its
length $e_i$ is even by the bipartition. Complement alternate
labels. Each edge from an $O$ row to a site changes just one point,
and each edge between sites changes $h$ points. The latter edges
each touch a site outside the shadow. There are at most $2B_0$
such edges on this path. Thus
$$
            2(u_1-u_0)\le e_i+2(h-1)B_0\le e_i+4d .
$$
In particular $e_i-1>0.9k$ by the depth choices. The internal
vertices on different arms are disjoint and each has weight at
least one. If all $c_i$ were nonzero, the total weight would
exceed $0.9ks$, whereas (3) gives at most $(2k+1)d$.
By (5) all $c_i$ must therefore be zero. By (7) no interior has
any positive $O$ row, or any positive row on side $Q$.

## Neither end part can carry the certificate

Any remaining internal $P$ vertex is isolated, because both
specified sites are also on $P$. The positive support is connected
and contains an $O$ row. It must therefore lie entirely in one end
part, including that part's specified sites. The first part is
bipartite, so its maximum weight is at least half its total weight,
contrary to $d>0$.

It remains to exclude the terminal part. Each upper set there
contains the full pairs of guards of exactly the $l$ terminal
blocks, and no other guard. When two windows share at least two
blocks their upper sets share at least four guards. When they have
just one common block, it is a boundary block for both windows and
each upper set contains its full $h$ points. This uses condition 2
on the orders and $r_i-u_1<3T$. For disjoint windows the two upper
sets share the two distinct nonguards $a_i,a_j$, since the last
departure is still in the last upper set, and belongs to the
other terminal.

Thus a site obtained by omitting a guard $p$ from a terminal-part
upper set meets **every** shadow site of this part. It retains at
least one guard of each of its $l$ blocks, so any terminal-part
upper set containing it has precisely those same blocks of guards
and contains $p$. In particular its conflicting $O$ rows are all
absent from the point star of $p$. To that star, after removing its
sites outside the shadow, we can add *all* such sites omitting $p$.
They are distinct from the remaining members of the star. Their
combined weight is at most $z(p)$ by maximality.

Let $M$ be the total weight of the shadow sites with $2l-1$ guards,
and $Z=\sum_{p\ {\rm guard}}z(p)$. The preceding comparison gives
$M\le Z$. Summing the point equations over the $2s$ guards now gives
$$
\begin{aligned}
       2s a &= 2l(B-B_0)-M+(2l+2)C+Z,\\
          0 &= 2l(d-B_0)-2\alpha+Z-M .
\end{aligned}
$$
The last right side is positive since $B_0<d$ are integers and
$\alpha<l$. This contradiction proves (1).

## Replay

[The integer replay](linear_defect.py) reconstructs the shortcut in
the sorted examples at $5\le k\le102$. It tests 35,008 interval
prefixes and computes all four conditional optima, including extra
disjointness edges, on 16 assemblies of paths. These mix individual
exchanges with groups of size $h$ to test both coefficients in (7).

The large cases use compact lists of the guard counts, interval
choices and arm words. For these particular witnesses the script
generates a binary linear family of words and checks the weight of
every nonzero word in its span. This suffices for all pair distances.
It checks the scheduling and numerical bounds without expanding the
billions of exchanges or solving a large integer program. The proof
of the lower bound is (3)–(7) and the two end arguments.

| Width | Rank | Arms | Total exchanges | Minimum word distance |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 30,000 | 20,001 | 300,030,000 | 49 |
| 3 | 150,000 | 100,001 | 7,500,150,000 | 313 |
| 4 | 80,004 | 40,003 | 1,600,240,008 | 159 |
| 7 | 70,007 | 20,003 | 700,210,014 | 136 |
| 15 | 180,000 | 24,001 | 2,160,180,000 | 393 |

## All sufficiently large ranks, without the divisibility condition

The same conclusion (1) holds with $l=\lceil k/h\rceil\ge10{,}001$
for **all** $h\ge3$. In particular the bound is uniform when the
width varies with the rank in this range. We detail the changes
to the construction.

Write $k=hl-r$ with $0\le r<h$ and again $s=2l+1$. Shorten block
$j$ by
$$
        d_j=\lfloor 2r(j+1)/s\rfloor-\lfloor 2rj/s\rfloor .
$$
The total size becomes $hs-2r=2k+h$. Each length-$l$ window has
size $k+e_i$ with
$$
                  e_i\in\{\lfloor r/s\rfloor,\lceil r/s\rceil\},
$$
since $2rl/s=r-r/s$. Keep the original rule using increments of
$\lfloor kj/s\rfloor$ for root counts.

For $h\ge4$ each block still has at least one of each type and at
least three points. Indeed the root count is at most $\lceil h/2\rceil$
and $d_j\le\lceil (h-1)/l\rceil\le\lfloor h/2\rfloor-1$.
For $h=3$, move a root designation in any shortened block with
two roots to a full block with only one. There are at most four
such moves and more than four possible receiving blocks. Therefore
the root count in any interval differs from its length times $k/s$
by at most five. Choose the two guards per block after this
adjustment.

Choose the eight intervals and the one for each arm as above.
In every interval of $w$ blocks the number of nonguard exterior
points is within six of $w((k+h)/s-1)$ by subtracting root counts
and one guard per block. This leaves more than $2p$ in each of
the eight intervals. For instance $(k+h)/s\ge h/2- h/(2s)$ and
$\lfloor s/8\rfloor\ge l/4-1$. Remove from the **terminal only**
$e_i$ nonguard exterior points of its window, avoiding both
boundary blocks and the chosen interval. The eligible region has
at least $l-2-\lceil s/8\rceil$ blocks in at most two intervals,
which by the same estimate supply more than $h$ such points.
This leaves $k$ points in the terminal, with all root incidences
and all guard incidences unchanged. Its disjointness graph is
unchanged since a shared block gives shared guards. The proof of
the upper certificate still applies.

For the last departure $a_i$ take a nonguard root in the length
$l-2$ interval
$$
                 i+l+2,\ldots,i+2l-1\pmod{s}.
$$
It exists by the root count estimate, since $k/s>1.49$.
These blocks belong to both disjoint neighbors of $E_i$ and also
to the window ending at $i$. This last requirement addresses a
shared block of size two. In fact if two windows share only that
block, one starts at its index $i$ and the other ends there.
Their late upper sets share the two guards and also $a_i$,
present until the last departure on the first arm and a retained
root point of the other terminal. Thus the three-point overlap
needed in the terminal argument is preserved even in this case.

Use the same arrival construction. The chosen interval of the arm
has lost no point. When another arm uses a different interval, its
prefix in the paired points of the first arm can lose up to $e_j$
points due to terminal shortening. Thus at most $4+e_j$ pairs can
be split and $p-4-e_j>T/20$ since $e_j\le h\le T/100$. For an
arm using the same interval, no paired point was removed. The word
proof of (2) still holds.

For clarity the numerical bounds used thereafter are valid with
$$
     k/2-5\le r_i\le k/2+h+5,\qquad
     h\le T/100,\qquad l\le k/3+1 .
$$
In particular $r_i-l-1>6T+2h$ and $T/2<r_i-u_1<3T$.
The same two separator depths work. In (4) one has
$B_0\le(2+h/k)\alpha$ and $h\alpha/k<1$, giving the same integral
bound. All subsequent inequalities use these bounds, the actual
$n=2k+h$, and the incidences and overlaps just verified. This
proves the extension.

[The block replay](linear_defect_all_ranks.py) checks the
adjustments for every remainder at several fixed widths and
for selected widths much larger than the window length.
