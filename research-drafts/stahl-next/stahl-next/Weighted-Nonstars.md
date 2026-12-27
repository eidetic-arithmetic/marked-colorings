# The order of a first Stahl failure

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A weighted nonstar bound

Write $e(S)=\sum_{i\in S}e_i$ for arbitrary nonnegative integer
point weights on $[n]$, and $W=\sum_i e_i$. A nonstar is an
intersecting family of $k$-sets with no common point. Repetitions
among the families are allowed. For $M$ nonstars let $a(S)$ count
the families containing $S$, with multiplicity. Put
$$
  B=\frac{n^2}{2k(k-1)},\qquad
  L(S)=(1+e(S)-a(S))_+,\qquad L=\sum_{|S|=k} L(S).
$$

**Theorem.** For all sufficiently large $k$, uniformly for
$k^2\le n\le\exp(k^{1/10})$ and $2048/\log k\le\epsilon\le1/2$,
$$
       M-W\le(1-\epsilon)B
       \quad\Longrightarrow\quad
       L\ \ge\ \left(\frac{\epsilon n}{1024k}\right)^k .
$$
The same conclusion holds for the loss at any greater demands.
In particular there is no bound on the largest point weight in
the hypotheses.

[Using minimality throughout](Backward-Pairs.md#a-smaller-quadratic-bound)
improves the following leading constant from two to one.

**Corollary.** If Stahl's formula fails at rank $k$, the first
failing order satisfies
$$
         n<\frac{2k(k-1)}{1-2048/\log k}
           =(2+O(1/\log k))k^2
$$
for all sufficiently large $k$. This includes the formula with
arbitrary point weights and arbitrary positive base demand.
The [last step](#where-to-look-for-a-counterexample) uses minimality
of the order. It does not rule out failures at larger orders
conditional on an earlier failure.

The starting point is Kiselev and Kupavskii,
[Trivial colors in colorings of Kneser graphs](https://arxiv.org/pdf/2012.14528),
Theorem 5, Lemma 12 and Theorems 13–14. Their ordinary nonstar
argument covers classes by pairs with a small probability of
exceptions, then looks for an independent set missing the exceptions.
Here the budget of pairs depends on $M-W$. Assigning $k$ pairs
to *every* near-star would charge for all $M$ colors. The crucial
step is to [pay for the marks](#paying-for-the-marks) before
forming the graph. We also need an independent-set count valid
after exposing both hits and misses.

## A decomposition and two probability estimates

Suppose $M-W\le(1-\epsilon)B$ and
$L<(\epsilon n/(1024k))^k$. Write
$A=\binom{n-1}{k-1}$ and $N=\binom nk$. By Hilton–Milner,
each family has size at most
$$
       A-\binom{n-k-1}{k-1}+1\ \le\ 3A/4.
$$
Indeed the ratio of the subtracted binomial to $A$ is increasing
in $n$ and tends to $e^{-1}$ at $n=k^2$. Since $L<N$,
$$
       N+WA-L\le 3MA/4,\qquad W\le 3M/4,\qquad M\le4B.
$$

Put $R=\lfloor k^{1/3}\rfloor$. The covering number of a family
is the minimum size of a set meeting every member. We take it to
be zero for the empty family. For each color family $\mathcal F$
use the following rules.

* If some point $x$ has a link
  $\{F\setminus\{x\}:x\in F\in\mathcal F\}$ of covering number
  greater than $R$, choose one such center. Every member through
  $x$ contains a pair $\{x,y\}$ with $y$ in a fixed member
  avoiding $x$. Every other member meets the entire link.
* Otherwise, if $\mathcal F$ has covering number greater than $R$,
  every member meets the entire family.
* In the remaining case, choose at most $R$ points meeting the
  family and, for each, at most $R$ points meeting its link.
  Every member contains one of the resulting at most $R^2$ pairs.

There is thus at most one exceptional event per color, that the
site meets every member of a specified family of sets of size
at most $k$ and covering number greater than $R$.

In a product sample with inclusion probabilities at most
$(\log k)/(16k)$ each such event has probability at most
$\exp(-k^{1/6})$. Query a member avoiding the points already
found in the sample. Test its unexamined points up to the first
hit, stopping the process on a miss of the whole member. The
covering number guarantees a new query while there have been
fewer than $R$ hits. Each conditional miss probability is at least
$(1-(\log k)/(16k))^k\ge k^{-1/8}$. To meet the family requires
$R$ successes, proving the estimate. On a uniform $k$-subset of
a fixed $u$-set, with $\rho=k/u\le(\log k)/(32k)$, the probability
is at most $2\exp(-k^{1/6})$. Sample on the $u$-set at rate
$2\rho$ and take a uniform $k$-subset conditional on obtaining
at least $k$ points. This conditioning costs a factor at most two
by the binomial tail bound, and meeting the family is increasing.

## Paying for the marks

Let $r_x$ count the colors assigned center $x$, and put
$$
 U=\{x:e_x>r_x\},\qquad D=\sum_{x\in U}(e_x-r_x).
$$
For a set $S$ let $P(S)$ count the contained pairs from the
**last** case of the decomposition, with multiplicity. Let $J(S)$
count all exceptional events occurring on $S$. For every $k$-set,
$$
    \sum_{x\in S\cap U}(e_x-r_x)
      \ \le\ \sum_{x\in S\setminus U} r_x + P(S)+J(S)+L(S).
      \tag{1}
$$
Indeed a centered class contributes at most the indicator that
its center is present plus its exception. This deliberately
forgets its second point.

We claim $D\le\epsilon B/2$. Put $p=32k/(\epsilon n)$ and
$q=2k/n$, so $2p\le(\log k)/(32k)$. First suppose $|U|\ge k/(2p)$.
Use a uniform $k$-subset of $U$ in (1), with $\rho=k/|U|\le2p$.
Each specified $k$-set has probability at most $\rho^k$, by
$\binom{|U|}k\ge (|U|/k)^k$. Taking expectations gives
$$
    \rho D\le MR^2\rho^2+2M\exp(-k^{1/6})+L\rho^k.
$$
Here $R^2\rho=o(\epsilon)$ and $L\rho^k\le16^{-k}$.
Dividing by $\rho\ge k/n$ gives $D=o(\epsilon B)$, since
$n\le\exp(k^{1/10})$.

If $|U|<k/(2p)=\epsilon n/64$, take a product sample $Z$ at
rates $p$ on $U$ and $q$ elsewhere. On the event
$|Z\cap U|\le k$ and $|Z\setminus U|\ge k$, extend $Z\cap U$
to a $k$-set $S\subseteq Z$ by a fixed rule. Use (1) on this
event only. Each $x\in U$ occurs on success with probability
$p(1-o(1))$, uniformly, by the binomial tail bounds conditional
on $x\in Z$. Indeed the other points in $U$ have total mean
at most $k/2$ and outside there are at least $2k(1-\epsilon/64)$
in expectation. On the right we can count the points, pairs and
exceptions on the whole sample. Each fixed site can be chosen
only when it is contained in $Z$, of probability at most $p^k$.
Consequently
$$
      p(1-o(1))D\le qM+MR^2p^2+M\exp(-k^{1/6})+Lp^k .
$$
Using $q/p=\epsilon/16$, $M\le4B$ and the same error estimates
as before gives $D\le\epsilon B/4+o(\epsilon B)$, as claimed.

Reserve $\min(r_x,e_x)$ centered colors at each point $x$.
This reserves $W-D$ colors. Outside the exceptional events their
joint contribution at any site is at most $e(S)$. Make a graph
$H$ of all pairs from the remaining colors, now including the
pairs at the remaining centers. Each remaining color costs at
most $k$ edges since $R^2\le k$. Thus
$$
 |E(H)|\le k(M-W+D)
            \le(1-\epsilon/2)\frac{n^2}{2(k-1)}.
 \tag{2}
$$
Every independent $k$-set of $H$ outside all the exceptional
events loses at least one incidence. Exceptions from reserved
colors still count.

## Independent sets after conditioning

Trim from $H$ the vertices of degree greater than $n/k^{3/4}$,
at most $O(n/k^{1/4})$ vertices by (2). Use the uniform distribution
on independent $k$-sets in what remains. The following count both
justifies this choice and permits adaptive queries.

In **any** induced subgraph on $v\ge(1-\epsilon/16)n$ vertices
write $I_j$ for its number of independent $j$-sets and $m$ for
its number of edges. For $1\le j\le k$ we have
$$
 \frac{I_j}{I_{j-1}}\ \ge\
   \frac{v-(j-1)(1+2m/v)}{j}
          \ \ge\ \frac{\epsilon n}{4k} .
 \tag{3}
$$
The second estimate follows by (2), $k=o(\epsilon n)$ and
$(1-\epsilon/16)-(1-\epsilon/2)/(1-\epsilon/16)\ge3\epsilon/8$.
For the first, count cliques in the complement. Let $d_i$ be
the mean number of extensions by one vertex of an $i$-clique,
so $d_i=(i+1)I_{i+1}/I_i$ and $d_1=v-1-2m/v$. For $i\ge2$
sum the extension counts of the $i$ faces of size $i-1$ of an
$i$-clique. Its vertices each count once, and any other vertex
counts at most once unless it extends the clique, when it counts
$i$ times. Averaged over the clique this gives at most
$v+(i-1)d_i$. Counting by faces instead gives the sum of squares
of their extension counts divided by $I_i$, at least $i d_{i-1}$
by Cauchy–Schwarz. Thus $d_i\ge v-i(1+2m/v)$ inductively,
with positivity up to $i=k-1$ guaranteeing the cliques needed
at the next step. This is the clique ratio argument of
Khadžiivanov and Nikiforov.

Fix one exceptional event and run the same adaptive test. After
hits $A'$ the remaining $\ell=k-|A'|$ sample points form a uniform
independent $\ell$-set on the remaining vertices, **deleting all
queried points and all neighbors of hits**. This holds conditional
on each possible transcript since the queries are deterministic
given the answers. Let $F$ be the available part of the next
query, of size at most $k$. Even after removing $F$, at most
$$
     O(n/k^{1/4})+(R+1)k+R n/k^{3/4}=o(\epsilon n)
$$
vertices in all have been removed. Apply (3) on this last graph.
There are $I_\ell$ completions missing $F$. For each $T\subseteq F$
of size at most $\ell$, at most $I_{\ell-|T|}$ completions use
exactly $T$ in $F$. Thus the conditional miss probability is at least
$$
      (1+4k/(\epsilon n))^{-k}\ge
        \exp(-4k^2/(\epsilon n))\ge k^{-1/8}.
$$
Meeting the entire family has probability at most
$\exp(-k^{1/6})$. A union bound over at most $4B$ events costs
less than half the independent sets. By (3) on the trimmed graph
this leaves at least $\tfrac12(\epsilon n/(4k))^k$ sites with
positive loss, contradicting the assumption on $L$.

## Where to look for a counterexample

For $b=qk-r$ with $0\le r<k$ the target is $qn-2r+W$.
A marked saving gives a uniform one by adding stars to equalize
the weights at their maximum. The
[two-name descent and star removal](Stahl-Five.md#one-demand-suffices)
work in every rank. Take a least failing $n$ and descend to
$b=(q-1)k+1$. We have $n>2k$ by the matching case. Enlarge
every color with a common point to a star, padding first to
$qn-2k+1$ names. At each point the star count $a_i$ is at most
$q-1$ by restriction off that point and minimality of $n$.
Removing all stars leaves a nonstar cover at $1+e(S)$ with
$e_i=q-1-a_i$ and $M=n-2k+1+W$.

If $n\ge k^2$, the Hilton–Milner bound is at most
$k\binom{n-2}{k-2}+1\le k^2 A/n$ for large $k$. Hence
$n/k+W\le(n+W)k^2/n$ and $n\le k^3$. The theorem applies with
$\epsilon=2048/\log k$ and gives
$(1-\epsilon)n^2/(2k(k-1))<n-2k+1<n$. This proves the corollary.
The case $n<k^2$ is immediate.

The leading constant two is a real limit for this test of
nonstar covers. At $n=2(k-1)^2$ the construction of Kiselev and
Kupavskii, [Proposition 7](https://arxiv.org/pdf/2012.14528),
covers with $n-2k+2$ nonstars at zero weights. This is the
ordinary optimum. To improve the constant for **savings**, one
has to exploit the difference of one color, or additional
structure forced by positive weights.
