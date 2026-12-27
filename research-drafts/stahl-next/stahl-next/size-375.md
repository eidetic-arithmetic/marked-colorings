# A pair or two four-sets at size 375

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be any intersecting family of $f\ge375$ five-sets on
thirteen points. At a maximum-degree point $x$ let $H$ consist
of the $g$ members missing $x$. Then **$g\le120$**, and one of
the following holds.

* There are at most thirteen exceptions.
* A pair lies in all but at most two exceptions.
* Two four-sets suffice, with every exception containing one
  of them. This alternative is needed only for $14\le g\le22$.

For example take two four-sets on the twelve other points meeting
in one point. Take all sixteen extensions off $x$, and through
$x$ take all sets meeting both four-sets. The latter number is
$495-2\binom84+\binom54=360$. No pair occurs in more than nine
exceptions. Thus the third alternative is needed already at
size 376. The center is of maximum degree since any other point
occurs in at most $165+16$ members.

Run `leancap-run python3 -B size_375.py`. The
[checker](size_375.py) uses [the variance and shadow bounds](thirteen.md#excluding-high-diversity)
without maximality. Write $K(a,k,i)$ for the minimum $i$-shadow
of $a$ distinct $k$-sets. The number $D=495-f+g$ of absent
four-sets at $x$ satisfies
$$
                    K(g,7,4)\le D\le g+120 .
$$

## Using the maximum degree twice

For a point $y\ne x$ write $d$ for its degree in $H$. Among the
absent four-sets at least
$$
           A=\max(K(d,7,4),K(g-d,6,4))
$$
avoid $y$, and at least $K(g-d,6,3)$ contain $y$. Indeed restrict
the complements of the two types of exceptions to the eleven
points off $x,y$. In particular $A+K(g-d,6,3)\le g+120$.

At most $330-A$ members through $x$ avoid $y$. The degree in
the **whole family** therefore satisfies
$$
 d+f-g-330+A\ \le\ \deg_F(y)\ \le\ f-g.
$$
Require $d+A\le330$, and also keep the lower bound.

For $g\ge170$ the maximum degree is at most
$495-K(170,7,4)=204$. Each degree is at least $f-288$ by the
[twelve-point diversity bound](thirteen.md#excluding-high-diversity).
With $\mu=5f/13$ this contradicts
$$
 \frac{330}{25}\left(\frac{66f^2}{1287}-10f\right)
     \le\sum_y(\deg_F(y)-\mu)^2
     \le13(204-\mu)(\mu-f+288).
$$

For $146\le g<170$ the shadow bound leaves only
$146,147,148,167,168,169$. In all six cases $375\le f\le377$
and the maximum degree is at most 229. For every possible $d$
the new lower bound on the whole degree is at least 101.
This also holds at $x$ since $f-g>101$.

For numbers in $[l,u]$ of prescribed sum $5f$ the variance sum
is at most
$$
              13(u-\mu)(\mu-l)-r(u-l-r),\qquad
              r=(5f-13l)\bmod(u-l).
$$
Indeed moving two interior entries apart until one reaches an
endpoint increases the sum of squares. The last interior entry,
if present, must be $l+r$. Use this bound with $l=101,u=229$
in the same variance comparison. It is strictly below the
required lower bound for each of the three sizes.

## The upper range

At $120\le g<146$ only $120,121,122,125,126,127$ survive the
shadow bound. In every case $d\le120$ and two points $y,z$
have $d\ge118$. Otherwise even one degree of 120 and eleven
copies of the largest allowed value below 118 fall short of
$5g$. Thus at least $236-g\ge109$ exceptions contain $y,z$.

A member through $x$ avoiding $y,z$ would forbid $\binom63=20$
of the 120 possible exceptions through $yz$. Thus every member
through $x$ meets $y,z$. At most 18 members lie outside the
triangle on $xyz$. One avoiding all three would cost at least
60 members of the triangle, impossible. The other outside
members use only $y$ or only $z$ out of that triple.
If both types occur each rules out at least twenty triangle
members through its opposite pair. One of each would give size
at most $405-40+2$. Two of one type rule out at least
$K(2,6,3)=30$ through that pair, giving at most $405-50+18$.
Both bounds are below 375. Hence one of $y,z$ lies in every
exception, so $g\le120$ and the pair misses at most two.

## The lower range

For $23\le g\le119$ use [the two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
with charge 120 and the slopes from [fourteen points](wide_fourteen.py).
It forces two degrees of at least $g-1$ in $H$.

Here is a useful refinement in [the common checker](thirteen.py).
After specifying $t$ high degrees and the largest remaining
degree $d$ at a point $u$, let $s$ be the degree sum of the
other $n=11-t$ points. For each possible degree $b$ among these
points require $b\ge s-(n-1)d$. Their codegrees with $u$ sum
to **at most $4d$**, since each exception through $u$ uses four
other points. Thus if the smallest allowable codegree times
$n$ exceeds $4d$, discard the configuration. For example at
$g=41$ one high degree of 41 and $d=15$ would require all ten
other degrees to be 14 or 15. Either gives codegree eight by
the two-point test, and $80>60$.

For $14\le g\le22$ use [the greedy prefix search](thirteen.md#small-exception-lists)
for a pair with two outliers. Also accept a cover by two
four-sets. To check the latter, try every four-subset of the
first exception and intersect all exceptions missing that
four-set. Four common points suffice. Either check can close a
branch early when it works even on the prefix together with
all remaining candidates. For the pair test at that step try
pairs inside any of the first three exceptions. In increasing
order of $g$ the searches visit
`24732, 39012, 38485, 52910, 54349, 55557, 72340, 100133, 100251`
prefixes.
