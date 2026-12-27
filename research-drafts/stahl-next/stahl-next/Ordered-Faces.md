# One random order for growing word sets

**Jason Gray and Nick Etz**

Mathematical investigation and drafting assisted by OpenAI models.

[Growing faces](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates) ·
[Earlier bound without an edge hypothesis](Error-Transversals.md#the-first-three-units-are-sublinear-for-bounded-weights)

## Any number of extra labels

Take $N=2sn+\Delta$ binary labels on the $n$-cube, opposite at
antipodes, for integers $s\ge0,\ \Delta\ge1$. Let $r$ be the
first distance of excess at least $\Delta$ over $2s$ times input
distance. Without any hypothesis on changes on an edge,
$$
                 \boxed{r\ll\Delta\sqrt{n\log(2+N/\Delta)}}.   \tag{1}
$$
The constant is absolute. This also holds on $J(2n,n)$ by
restricting to any matching cube. For fixed $\Delta$ and polynomial
weights the bound is $O(\sqrt{n\log(2n)})$. For fixed $\Delta$
it is sublinear for $\log(2s+2)=o(n)$.

A connected family of short-range readings can have
[arbitrarily long paths](Four-Extra-Distance.md#where-the-argument-changes).
We choose a random order on words once, before any restrictions.
A new choice then costs only a change in the logarithm of the
support size, plus the proportion of old words we lost.
The loss estimate only needs the mark bound.

## The word sets

Assume $r\ge2$. The excess is at most
$(\Delta-1)\lceil n/(r-1)\rceil$ by splitting paths and
changes from $E$ to $\Delta-E$ under complementation at one
end. Thus it is bounded in absolute value by $O(\Delta n/r)$.
Use [uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
and the [lists and marks](Growing-Faces.md#application-to-complementary-labels)
to get a binary word $W(x)$ of length $N$ and at most
$L=O(\Delta n/r)$ marked axes $B(x)$ at each corner. Equal
words imply distance at most $n-r$. On pairs differing only
on axes unmarked at both ends, word distance equals excess.
In particular on any such pair at distance less than $r$,
$$
          d_H(W(x),W(y))\le\Delta-1,\qquad
          |B(x)\triangle B(y)|\le\Delta-1 .
$$
The second bound holds because each error bit has one owner
and the short axes are fixed.

Use the [face through $x$ free on $I\setminus B(x)$](Growing-Faces.md#a-lemma-on-words-and-marked-coordinates)
for $|I|<r$. Let $A(x,I)$ be its distinct words at corners
marking no free axis. This includes $W(x)$. All these words are
within distance $\Delta-1$ of $W(x)$. In particular, with natural
logarithms,
$$
     0\le \log|A(x,I)|\le H:=\Delta\log(eN/\Delta).
$$
Indeed multiply each term of the binomial sum through $\Delta$
by $(\Delta/N)^j\ge(\Delta/N)^\Delta$ and use
$(1+\Delta/N)^N\le e^\Delta$.

## Price of a new minimum

For nonempty sets $A,A'$ of words, each of size at most $e^H$,
write $\ell=|A\setminus A'|/|A|$. In one common uniform random
order the probability their least words differ is
$1-|A\cap A'|/|A\cup A'|$. We use the bound
$$
      \Pr(\min A\ne\min A')
       \le \log|A'|-\log|A|+2(H+1)\ell.                         \tag{2}
$$
If $\ell\ge1/2$ the right side is at least one. Otherwise the
chance that the least old word is lost is $\ell$. The chance
that the least new word is outside $A$ is at most
$\log(|A'|/|A\cap A'|)$ by $1-1/u\le\log u$ for $u\ge1$.
Add the two estimates and use $-\log(1-\ell)\le2\ell$ and
$H\ge1$.

For fixed $x,I$, grow the mask by a uniform $j\notin I$ to
$I'=I\cup\{j\}$, with $|I'|<r$. For each word in $A(x,I)$
choose a clean witness before selecting $j$. Unless that
corner marks $j$, it remains clean. Even when $x$ marks $j$
the old free mask simply stays unchanged. Thus
$$
             \mathbb E_j\frac{|A(x,I)\setminus A(x,I')|}
                                     {|A(x,I)|}
                             \le \frac{L}{n-|I|}.                \tag{3}
$$

## The distance estimate

We can assume $r\ge20\Delta$. Choose $R=\lfloor r/(10\Delta)\rfloor$
and $t$ uniform from $0,\ldots,R-1$, then a uniform mask $I$ of
size $t$ and a uniform $j$ outside it. Use uniform $X$ independent
of these choices and write $Y=X^j$. Choose the common random
order independently. Write $D_I(x)=\min A(x,I)$.

Given $I$ and the order, each class of $D_I$ has diameter at most
$n-r+2t$, since the chosen word occurs within $t$ of the initial
corner. Thus by [mean degree and diameter](Growing-Faces.md#mean-degree-and-diameter)
as in [the edge count](Growing-Faces.md#counting-the-changes),
$$
                       \Pr(D_I(X)\ne D_I(Y))\ge7r/(10n).
$$

On the other hand (2) and (3) give
$$
             \Pr(D_I(X)\ne D_{I'}(X))
                      \le H/R+2(H+1)L/(n-R).
$$
Indeed the logarithmic differences telescope over $t$, since
$I'$ is uniform at its size. The same bound holds at $Y$ as
it too is independent of the masks and the order.

The chance that $j$ is marked at either end is at most $2L/n$.
Otherwise, conditional on $t,X,j$, the uniform $I$ avoiding $j$
meets $B(X)\triangle B(Y)$ with probability at most
$\Delta R/(n-1)$. Outside both events the enlarged faces
coincide, with the same clean corners and the same minimum.
Hence
$$
   \frac{7r}{10n}\le
      \frac{2H}{R}+\frac{4(H+1)L}{n-R}
          +\frac{2L}{n}+\frac{\Delta R}{n-1}.
$$
The last term is at most $r/(5n)$. Substitution gives
$r^2\ll H\Delta n$, proving (1).

## Why the number of labels matters

On the cube the order of (1) for fixed $\Delta\ge3$ is sharp
for $s\ge n^3$, with the trivial cap $r\le n$. In fact the lower
bound allows any set of distinct codewords on $2s$ bits with
pairwise distances below $\Delta$. Over all complementary
labelings **without an edge bound** we have
$$
           \max r\ \asymp_\Delta\
                  \min\{n,\sqrt{n\log s}\}\qquad(s\ge n^3,\ n\ge2).
                                                                  \tag{4}
$$
These are abstract cube examples. They need not extend site
palettes.

Write $m=n-1$. Partition the $m$-cube into at most $M$ classes,
with one distinct codeword $a(z)$ per class. Start with $2s$
copies of each input sign and $\Delta$ more copies of $x_1$.
On the first list of $2s$ copies reverse precisely the entries
indicated by
$$
                       a(z),\qquad z=x_1(x_2,\ldots,x_n).
$$
These labels are complementary since $z$ is unchanged by
complementing every input. At a pair with $x_1$ fixed the excess
is the code distance, less than $\Delta$. With $x_1$ changing
the excess is $\Delta$ minus the code distance. In that case
input distance is $n-d_H(z,z')$. Thus
$$
                 r=n-\max_{\text{classes }A}\operatorname{diam} A.
                                                                  \tag{5}
$$
With $M=2s$ use the unit vectors. Singletons then give $r=n$
when $2s\ge2^{n-1}$. An edge at fixed $x_1$ crossing classes
has excess two, explaining the need to distinguish this example
from the three-label edge theorem. More generally all words of
weight at most $\lfloor(\Delta-1)/2\rfloor$ work together.

For $n^3\le M<2^m$ take $b=c\sqrt{n\log M}$ and
$k=\lfloor(m-b)/2\rfloor$, with a sufficiently small absolute
$c>0$. For all large $n$ the uniform mass $\mu$ of a ball of
radius $k$ is at least
$$
           2^{-m}\binom mk\ \gg\ m^{-1/2}\exp(-C b^2/m)
                           \gg m^{-1/2}M^{-1/4}.
$$
Here $m/4\le k\le m/2$, and the first estimate follows from
Stirling's formula and the bounded second derivative of binary
entropy on $[1/4,1/2]$. Choose $M$ independent uniform centers.
The expected number of uncovered points is at most
$2^m\exp(-M\mu)<1$. Assign each point to one covering ball.
Each class has diameter at most $2k$, so (5) gives $r\ge b$.
This proves the lower bound in (4) with $M=2s$, and (1)
gives its upper bound.

## A refinement when edges are controlled

If each edge has excess at most $b$ with $1\le b\le\Delta$, the
same proof gives
$$
                         r\ll\sqrt{bHn}+\Delta H.                \tag{6}
$$
Indeed in (3) the expected lost fraction is at most
$\Delta/(n-|I|)$. If $x$ marks $j$ the face does not change.
For each witness $z$ the remaining axes that could lose this
word lie in $B(z)\setminus B(x)$, of size at most $\Delta-1$
by the clean comparison with $x$.

Use $R=\lfloor r/(10b)\rfloor$ assuming $r\ge20b$.
On unmarked edges the two mark sets now differ by at most $b$,
so the last term in the distance estimate is at most
$bR/(n-1)\le r/(5n)$. The witness term is now
$4(H+1)\Delta/(n-R)$, while direct endpoint hits still cost
$2L/n$. Thus $r\ll bHn/r+H\Delta+L$, giving (6) since
$H\ge\Delta$ and $L\ll\Delta n/r$.
