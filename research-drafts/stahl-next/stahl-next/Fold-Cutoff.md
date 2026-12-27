# How many copies of each point must be tested?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A uniform cutoff with prescribed losses

Let $k\ge2$, $n\ge2k$, $0\le r<k$ and take positive integral
point weights $u_i$. Write $U=\sum_i u_i$ and $u(S)=\sum_{i\in S}u_i$.
At each $k$-set $S$ permit $\ell(S)$ missing incidences, with
$\ell$ nonnegative integral and $L=\sum_S\ell(S)$. Let
$\pi(u,\ell)$ be the minimum number of intersecting classes
supplying at least
$$
                          (u(S)-r-\ell(S))_+
$$
memberships at each site. All constants below are deliberately
loose. Set
$$
       Q=10^{15}(3k)^{12}(2^k+L),\qquad v_i=\min(u_i,Q).
$$

**Theorem.** At every order, for every such vector and loss pattern,
$$
              \pi(u,\ell)=\pi(v,\ell)+\sum_i(u_i-v_i).             \tag{1}
$$
For $n>2k$, in any feasible cover with at most $U-2r$ colors
maximizing the number of full stars at that price, there are
**simultaneously** at least $u_i-Q$ full stars at each point $i$.

All uniform folds $qk-r$ are included by $u_i=q$. At zero loss
the bound on $q$ is $2^{k+O(\log k)}$, independent of $n$.
Together with the [order bound](Backward-Pairs.md#a-smaller-quadratic-bound)
it suffices, for large $k$, to test one fold $(Q-1)k+1$
at each order below $k^2/(1-320/\log k)$. Indeed
[completion and descent](Stahl-Five.md#one-demand-suffices)
give a saving at that residue at the first failing order. Equation
(1) brings higher folds down, and adding natural layers takes
lower ones up. The order bound uses the **first** failure.
Equation (1) itself works separately at every order, whether
or not the predicted price holds anywhere else.

There are two ingredients in the exponent. First, an average
approximation by stars can be made [uniform at the sites](#from-mean-error-to-error-at-every-site)
by walking between disjoint sets. The dependence on prescribed
losses is a separate error term of controlled **total** mass.
Second, if two colors at the same center cannot be merged,
one exception has to witness the conflict with the other color.
The uniform estimate bounds the number of conflicts witnessed
by each exception. A [shadow count](#the-shadow-of-the-conflicts)
then bounds the number of colors.

## Set up and the range far from twice the rank

The upper bound $U-2r$ follows by using the ordinary construction
at demand $k-r$ and a star for each unit of $u_i-1$. For (1)
we may take an optimum with as many full stars as possible.
Once the simultaneous assertion holds, remove $u_i-v_i$ stars
at every point. Conversely the same stars restore the original
demand. At $n=2k$ the price is the maximum over complementary
pairs of the sum of their two clipped demands. On any site with
a changed weight the demand is positive even after truncation
of all weights, since $Q>L$ and $k-1\ge r$. Thus every pair sum
drops by the same amount, proving (1) here too.

Take $n>2k$ and $M\le U-2r$ names maximizing the number of full
stars among feasible covers at this price. Any color contained
in a star can be filled to that star. Write $a_i$ for the actual
number of full stars at $i$ and put
$$
   N=\binom nk,\qquad A=\binom{n-1}{k-1},\qquad
   D=\binom{n-k-1}{k-1},\qquad \kappa=k/n .
$$
Write $p(S)$ for the actual number of colors at $S$. For the
density $\mu_c$ of each family $c$, Erdős–Ko–Rado gives
$\mu_c\le\kappa$. Averaging the demands gives
$$
 \sum_c(\kappa-\mu_c)\le r+L/N,\quad
 \mathbb E (p(S)-u(S)+r)_+\le r+L/N,                         \tag{2}
$$
with uniform $S$. By Hilton–Milner, the number $m$ of nonstars
is at most $(rN+L)/(D-1)\le 2(n+L)A/D$, since $D\ge k$.

At sites containing a fixed $x$, a nonstar has conditional
density at most $k(k-1)/(n-1)$ because each such member must
hit a fixed member missing $x$. A star elsewhere has density
$(k-1)/(n-1)$ there. Comparing supply and demand conditional
on $x$ and using $M\le U$ gives
$$
     \frac{n-k}{n-1}(u_x-a_x)
       \le r+\frac{L}{A}+\frac{m k(k-1)}{n-1}.                \tag{3}
$$
The ratio $A/D$ decreases with $n$. At $n=3k$ it is at most
$(2k+1)(27/16)^k$ by
$\binom{3k}k\le(27/4)^k$ and $\binom{2k}k\ge4^k/(2k+1)$.
For any $n>2k$ we have $A/D\le4^k$. Thus (3) suffices if
$n\ge3k$ or $k<120$. For the small ranks one may use
$2^k\le10^{12}(3k)^{10}$ on $2\le k\le119$ for the term
independent of $L$. The term involving $L$ in $m$ can always
be bounded by $L$, directly from $(rN+L)/(D-1)$.

In what follows $2k<n<3k$ and $k\ge120$.

## An average approximation by stars

Let $P$ average over the $k$-sets disjoint from its argument,
and put $\rho=k/(n-k)$. On the space spanned by indicators
of containment of $j$-sets, orthogonal to the preceding such
space, $P$ acts by
$$
             (-1)^j\frac{(k)_j}{(n-k)_j},
$$
where the products are falling factorials. Indeed the image of
the indicator for $J$ is the unsigned ratio times the indicator
of avoiding $J$. Expand by inclusion-exclusion and use symmetry
of $P$. The spaces are nested by summing over extensions and
exhaust all functions at $j=k$. In particular the eigenvalues
above level one have magnitude at most $\rho^2$.

For an intersecting family let $f$ be its indicator and
$\mu=\mathbb E f$, $\delta=\kappa-\mu$. Write
$f=\mu+\sum_{i\in S}b_i+g$ by orthogonal projection on the
constant and linear functions, with $\sum b_i=0$. Then
$$
 0=\langle f,Pf\rangle\ge
       \mu^2-\rho(\mu-\mu^2)+\rho(1-\rho)\|g\|_2^2 .
$$
Thus $\|g\|_2^2\le\delta/(1-\rho)\le n\delta$.

We give the elementary rounding details to keep the bound
uniform in the number of colors. One can assign a point $x$
to this family so that
$$
     \Pr[f(S)\ne [x\in S]]\le10^6 n^3\delta .                \tag{4}
$$
This is immediate unless $\delta<10^{-6}n^{-3}$. For two points
$i,j$, compare $S$ containing $i$ but not $j$ with $S-i+j$.
The conditioning event and its reverse have probability at
least $1/6$. Thus $b_i-b_j$ is within $6\sqrt{n\delta}$ of
$\{0,\pm1\}$, by the conditional mean of the two absolute
errors. Subtracting the smallest coefficient, round every
difference to zero or one, and write $I$ for the points rounded
to one. For some real $a$,
$$
           \|f-a-|S\cap I|\|_2\le7n\sqrt{n\delta}.
$$
The distance of $a$ to an integer is at most this bound.
Rounding $a$ to $z$ gives agreement of $f$ with $z+|S\cap I|$
except on a fraction at most $196n^3\delta<1/1000$.

If two points lie on either side of $I$, exchange two specified
points in $I$ for two specified points outside it. The source
and target events each have probability at least $1/144$, since
their probability is $(k)_2(n-k)_2/(n)_4$. On a positive fraction
both values would agree with the integer expression despite its
change by two. Constant expressions are excluded by
$1/4<\mu<1/2$. If $I$ or its complement is a singleton, both
values have to be Boolean, since both have probability at least
$1/3$. The complement of a star fails the approximation.
Indeed on $[n]-x$ Erdős–Ko–Rado
allows only a fraction $k/(n-1)\le1/2$ of the sets avoiding
$x$ to lie in our intersecting family. Thus the error for a
complement of a star is at least $(1-\kappa)/2$. Only the star
remains, giving (4).

Assign each color such a center, always using the actual center
of a full star. Let $b_x'$ count the colors assigned to $x$.
For a site $S$, write $X(S)$ for the number of **exceptions**
(colors present whose center is absent) and $Y(S)$ for the number
of **holes** (colors absent whose center is present). Set
$$
          B=10^6n^3(k+L/N),\qquad H=32n B .
$$
By (2) and (4), $\mathbb E(X+Y)\le B$. For the differences
$d_x=b_x'-u_x$ we have
$$
        \mathbb E|d(S)+r|\le 2B,\qquad d(S)=\sum_{x\in S}d_x,
$$
since the negative part of $p(S)-u(S)+r$ is at most $\ell(S)$.
The same swap of $i,j$ as before gives $|d_i-d_j|\le24B$.
Using the average of the $d_x$ and the last display, we get
$|d_x|\le27B$ at each point and $|d(S)+r|\le H$ at every site.

## From mean error to error at every site

The critical observation is that **every exception at $S$
creates a hole at a fraction $\rho$ of its neighbors**. A
disjoint neighbor containing its center cannot receive this
color. Also the total supply is $\sum_{x\in S}b'_x-Y(S)+X(S)$.
Consequently
$$
                 \rho X\le P Y,\qquad
                  Y\le X+H+\ell.                              \tag{5}
$$

Take $t=\lceil\log(2n)/\log(1/\rho)\rceil$. Then $t\le n^2$
and $\rho^{-t}\le4n$. For every $S,T$,
$$
     |N P^t(S,T)-1|
       \le \sum_{j=1}^k \binom nj \rho^{tj}
       \le (1+\rho^t)^n-1<1 .
$$
Indeed the orthogonal projector onto level $j$ has constant
diagonal by symmetry, equal to its dimension divided by $N$.
Its entries are bounded by this diagonal by Cauchy–Schwarz,
its rank is at most $\binom nj$, and the eigenvalue on that
level has magnitude at most $\rho^j$. In particular $P^tX\le2B$.

Iterating (5) gives
$$
 X\le 2\rho^{-t}B+\sum_{j=1}^t\rho^{-j}(H+P^j\ell).
$$
It follows that
$$
 \begin{split}
      \max(X(S),Y(S))&\le B_0+R(S),\\
      B_0&=10^9 n^7(k+L/N),\\
      R&=\ell+4n\sum_{j=1}^t P^j\ell,\qquad
      \sum_S R(S)\le 5n^3 L .                                  \tag{6}
 \end{split}
$$
The last inequality uses that $P$ is doubly stochastic. When
there are no losses (6) controls all sites at once by a polynomial
in the rank, even if the palette is arbitrarily large.

## How many conflicts can one exception witness?

Fix a point $x$. For each nonstar assigned to $x$, let $H_i$
be the family of its members missing $x$. None is empty.
For any two such colors $i,j$, some $E\in H_i$ and $F\in H_j$
are either identical or disjoint. Indeed, otherwise we may
combine the exceptions in a single class, putting in it also
all members through $x$ shared by both colors, and replace the
other class by a full star at $x$. This preserves every lower
bound and increases the number of full stars. It is the
[uncrossing operation](laminar.md#a-nesting-lemma-at-any-one-point)
in the case of disjoint lists.

Call a site bad if $R(S)>B_0$. First set aside colors with a
bad exception or with an exception $E$ for which some $E-v+x$
is bad. There are at most $20n^4 L$ such colors. Indeed
$\sum_{S\ {\rm bad}} X(S)\le 10n^3L$ by (6). Each bad neighbor
through $x$ has at most $n$ preimages $E$, each good preimage
carrying at most $2B_0$ exceptions. There are at most
$5n^3L/B_0$ bad sites.

Let $h$ count the remaining nonstars assigned to $x$. Each
$E\in H_i$ can witness a conflict with at most $4B_0$ colors.
Identical exceptions use at most $X(E)\le2B_0$ colors. For
disjoint ones fix **one** $v\in E$. Every $F$ disjoint from
$E$ and missing $x$ is disjoint from $E-v+x$, so its color is
among the at most $2B_0$ holes there. Thus
$$
                 |H_i|\ge (h-1)/(4B_0)
                 \qquad(1\le i\le h).                         \tag{7}
$$

## The shadow of the conflicts

Write $s=n-2k$. If $h>1+4B_0\,2^k$, (7) gives more than $2^k$
exceptions per color. The complements of these exceptions in
$[n]-x$ have size $k+s-1$. Every $(k-1)$-set contained in any
of those complements, extended by $x$, gives a hole in that
color. Define the real $a\ge k+s-1$ by
$$
                        \binom{a}{k+s-1}=2^k.
$$
By the Lovász form of the Kruskal–Katona theorem there are at
least $\binom a{k-1}$ such holes per color.

For clarity, here is the estimate uniform through the entire
interval $1\le s<k$. Put $v=a-(k+s-1)$. Then $v<k/3$.
In fact for $j=\lfloor k/3\rfloor\ge40$,
$$
   \binom{k+\lfloor k/3\rfloor}{k}
       \ge\binom{4j}{j}\ge (256/27)^j/(4j+1)>2^k .
$$
The middle bound uses a largest term of the binomial
distribution of parameter $1/4$. For the last, $(32/27)^j>
4(4j+1)$ at $j=40$ and the inequality persists by ratios.
Increasing the lower index $k$ to $k+s-1$ while keeping the
difference of indices fixed can only increase the binomial.
It follows that $v<\lfloor k/3\rfloor$. Thus
$$
 \frac{\binom a{k-1}}{2^k}
       =\prod_{i=1}^s\frac{k-1+i}{v+i}
       \ge\frac12\prod_{i=1}^s\frac{2k-1+i}{k+i}
       =\frac{A}{2\binom{2k-1}{k-1}}
       \ge\frac{A}{4^k}.
$$
For $i\le k-2$ the factorwise comparison is exactly
$k(k-1)\ge v(2k-1+i)$. For the one possible remaining
factor the left ratio exceeds one and the right is below
two. Hence $hA/2^k\le\sum_S Y(S)\le N B\le 3AB$, a contradiction.
This proves $h\le1+4B_0\,2^k$.

Finally
$$
          u_x-a_x\le27B+20n^4 L+1+4B_0\,2^k\le Q,
$$
since $n<3k$ and $N\ge2^k$. This proves the simultaneous
assertion and hence (1).
