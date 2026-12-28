# The cost of one exchange under common four-site laws

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol found the exact-mean rigidity argument and the matching examples at lower orders of observation in [Four-Site-Laws](Four-Site-Laws.md). Here we obtain a quantitative obstruction with no assumption on the overlap means.

## A gap independent of the number of layers

Let $n=2k+h$, $k\ge2$, $h\ge1$. Site $S$ is a $k$-set and needs exactly $b+e(S)$ different names, where $b\ge1$ and the marks are nonnegative integers. Write $W=e([n])$. The palette size is arbitrary.

Assume a probability law of actual lists on each set of at most four sites. Require the same marginal on every common subcollection, and disjoint lists at disjoint sites almost surely. We require no global law, symmetry, positivity of a moment matrix or special form of the overlap distribution.

Draw a uniform ordered pair $S,T$ differing by one exchange. Put
$$
  a=\mathbb E |P_S\setminus P_T|,\qquad r=b\bmod k,\qquad
  \delta=a-\frac Wn-\frac bk.
$$

**Theorem.** Always $\delta\ge0$. If $1\le r<k$, then
$$
              \boxed{\displaystyle
       \delta\ \ge\ \frac{1}{8k-4+k/(k-r)} .}                       \tag{1}
$$
At $r=0$ equality $\delta=0$ is attained by the point stars when the palette is large enough. At $r=1$ the improvement over the linear cost is asymptotically at least $1/(8k)$, however many full layers one adds. The example in [the pair kernel](Four-Site-Laws.md#the-exact-pair-kernel) has $\delta=0$ at $r=1$ for all widths above one. It gives coherent laws through three sites and even a separate realization of the pair data on each four-site set. Consistency on the shared triples makes a quantitative difference.

### Normalization

Add $s-e_i$ new full stars at $i$, with $s=\max_i e_i$. The new list size is $B=b+ks$ and the new mean exchange cost is $a+s-W/n$, so the excess over $B/k$ and the residue are unchanged. Mix the laws over a common uniform permutation of the source points. This preserves all marginal conditions. Below $P$ denotes the new lists. Write
$$
 d(A,C)=|P_A\setminus P_C|=\tfrac12|P_A\mathbin\triangle P_C|,
 \qquad d_t=\mathbb E d(A,C)\quad (|A\setminus C|=t).
$$
In particular $d_0=0$, $d_k=B$, $d_1=B/k+\delta$. The triangle losses
$$
             \beta_t=d_t+d_1-d_{t+1}\ge0\quad(0\le t<k)
       \qquad\text{satisfy}\qquad
             \sum_{t=0}^{k-1}\beta_t=k\delta .                     \tag{2}
$$
Only a three-site law is needed for this. If $A$ lies between $T$ and $D$ at successive distances $t,1$ on a shortest path, then
$$
       \mathbb E |(P_A\setminus P_D)\setminus P_T|
                         \le \beta_t .                             \tag{3}
$$
Indeed the triangle excess in half Hamming distance counts the names on which the endpoints agree and the middle disagrees, both possible patterns included. The left side counts just the pattern with the middle present.

## Sending a name toward two disjoint sites

Use the two kinds of triangles on the Johnson graph. Let $L$ be the expected number of names present on two **specified** vertices of a lower triangle $K+i,K+j,K+l$ and absent on the third. Let $U$ count in expectation the names present on one **specified** vertex of an upper triangle and absent on the other two. Here $|K|=k-1$ and an upper triangle consists of three $k$-subsets of one $(k+1)$-set. Symmetry makes the choice of the specified vertices immaterial.

**Lemma.**
$$
                    L\le2\delta,\qquad U\le\frac{2k}{k-1}\delta .   \tag{4}
$$

For the lower triangle take $A=K+i$, $C=K+l$, $D=K+j$. Choose disjoint $T,T'$ avoiding $j$, with $T$ containing $i$ and $T'$ containing $l$. For any $0\le t\le k-1$ split $K$ into $k-1-t$ points in $T$ and $t$ in $T'$. Complete $T,T'$ with $t,k-1-t$ points respectively outside $K+i+j+l$. There are at least $k-1$ such points. The distances on $T,A,D$ are $t,1$ with endpoints at distance $t+1$. The same holds on $T',C,D$ with $t'=k-1-t$.

In the law on $(A,C,D,T)$ every name in $(P_A\cap P_C)\setminus P_D$ either pays (3) on $T,A,D$ or belongs to $(P_T\cap P_C)\setminus P_D$. The **expected size of the latter set is shared** with the law on $(T,C,D,T')$. In that law it is bounded by (3) on $T',C,D$ since $P_T$ misses $P_{T'}$. Thus $L\le\beta_t+\beta_{k-1-t}$. Average over $t$ and use (2). This proof never takes a joint law of five sites.

For the upper triangle take a $k$-set $A$, distinct $i,l\in A$, $j\notin A$, and $D=A-i+j$, $C=A-l+j$. Partition $A$ into $k-t$ and $t$ points with $i$ in the first part and $l$ in the second, for $1\le t\le k-1$. Complete those parts to disjoint $T,T'$ avoiding $j$, using $k$ points outside $A+j$. Now $T,A,D$ and $T',A,C$ give (3) with $t$ and $k-t$ respectively. In the first law on $(A,C,D,T)$ the names in $P_A\setminus(P_D\cup P_C)$ either pay the first loss or lie in $(P_T\cap P_A)\setminus P_C$. In the second law on $(T,A,C,T')$ the latter set pays the second loss. This proves $U\le\beta_t+\beta_{k-t}$, giving (4) since $\beta_0=0$.

## Carrying an integer along a path

The expected absolute difference of the lengths of two edges of a lower triangle is at most $2L$. Indeed from their common vertex the names unique to it cancel, leaving a difference of two of the counted patterns. In an upper triangle read the two differences toward the common vertex instead. The names at both other vertices but missing at the common vertex cancel, leaving an estimate $2U$.

For two consecutive edges on a shortest path, the shared vertex can be written as $A$, and its neighbors as $A-i+j,A-l+p$ with four distinct points involved. Insert the fourth vertex $A-i+p$. Comparing the two lengths through the length from $A$ to that fourth vertex uses one triangle of each kind. The law on these four vertices therefore gives
$$
        \mathbb E|d(A,A-i+j)-d(A,A-l+p)|
             \le 2L+2U\le 4\delta+4k\delta/(k-1).                  \tag{5}
$$

Take a shortest exchange path $S_0,\ldots,S_k$ between disjoint sites. We may couple the successive laws on
$$
                  (S_0,S_{j-1},S_j,S_{j+1}),\qquad 1\le j<k ,
$$
ignoring repetitions. At each stage sample the new list conditionally on the preceding common triple. Each prescribed window law is retained by marginal consistency. No assertions are made about other quadruples in this coupling. In particular (5) is available on every consecutive triple because it concerns only the three lists after the auxiliary vertex is marginalized out.

With $X_j=d(S_{j-1},S_j)$ the sum $\sum_j X_j$ is at least $B$ by disjointness at the ends and has expectation $B+k\delta$. Since these are integer lengths, (5) and the union bound give
$$
                 \Pr(\text{some change of length})\le(8k-4)\delta .
$$
On the complementary event the sum is divisible by $k$ and must exceed $B$ by at least $k-r$ when $r\ne0$. Thus
$$
                  k\delta\ \ge\ (k-r)\big(1-(8k-4)\delta\big),
$$
which proves (1).

## What the estimate certifies

At the linear mean, (4) rules out the two incompatible local patterns exactly. Formula (5) then transports one integer through the entire comparison. The argument uses only finite probability spaces. In particular it also applies to a single actual coloring.

The price of a palette is a separate issue. For a saving the available upper bounds on $d_t$ need not imply an upper bound on $\delta$ smaller than (1). In the symmetrized unmarked problem a common neighbor gives $d_t\le M-2B$ for $t\le h$, where $M$ is the palette size. This can be far above (1). A future proof using this result must extract a stronger upper estimate, or charge the two patterns before averaging them across contexts.
