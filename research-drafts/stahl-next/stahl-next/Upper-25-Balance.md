# Splitting the exterior rank of a link

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on $17\le n\le25$ points take maximal
classes and count deficient four-sets without any five-extension
choice. The following are lower bounds on the number of these
**four-extension-only** sites.

| Hypotheses | Lower bound |
|---|---:|
| Mass seven, no Hilton–Milner class with marked center | 6 |
| Mass eight | 5 |
| Mass nine | 31 |
| Mass ten | 39 |

This completes [the mass-eight case](Upper-25-Mass.md#theorem)
of the conflict count. At mass seven, having five-extension choices
everywhere now requires at least one Hilton–Milner class at a mark,
with no three at the same marked center.

## Four-set families with low rank and bounded degree

Write $U(h,u)$ for the [colex sum](Upper-25-Tradeoff.md#from-exterior-rank-to-a-shadow)
with excess ground size $b=m-9$. Take a family of four-sets on
$N=a+b$ points whose products on generic vectors in dimension $a$
have rank at most $u$. Suppose its maximum degree is at most $c$.
For $a=7,8$ the following bound counts its members:
$$
 \max_{0\le r\le\min(u,\binom{a-1}4)}
 \min\left(\left\lfloor\frac{N D_r}{4}\right\rfloor,
                         D_r+U(a-5,r)\right),                 \tag{1}
$$
where
$$
 D_r=\min\left(c,U\left(a-4,\min\left(u-r,\binom{a-1}3\right)\right)\right).
$$

Indeed choose a point $y$ of maximum degree. Project the ambient
space along its vector into dimension $a-1$, giving generic vectors
on the other points. Write $r$ for the rank of the products of
the four-sets avoiding $y$ after projection. The products on
four-sets through $y$ lie in the kernel of that projection on the
fourth exterior power. Their rank equals the rank of the triple
products after removing $y$ and projecting, as seen by taking the
vector of $y$ first in a basis. Thus the two projected ranks
**sum to at most $u$**. Apply the colex bound separately to the
two parts, with $b$ unchanged. The degree at $y$ is at most $D_r$,
also bounding total size by the degree sum. This proves (1).

## Two uses of the split

Use the [projected conflict comparison](Upper-25-Mass.md#pricing-the-original-conflicts-on-a-smaller-ground)
for an original non-Hilton–Milner class $F$ with deletion cost
$d>0$. Retain $m$ points and let $t$ count the original transversal
pairs on these points. Apply (1) in each case with
$$
         u=\binom a4-d,\qquad c=\binom{N-1}3-\binom{m-7}3.
$$

* For $t=0$, take the link of any retained point $x$. Remove up
  to $d$ witnesses as in the [link bound](Exterior-Links.md#a-link-bound-in-arbitrary-rank).
  The remaining four-sets have rank at most $70-d$ in dimension
  $a=8$, on $N=m-1$ points. For any other point $y$ some original
  member misses $x,y$. Its at most five retained points must be hit
  by every member through the pair. This gives the stated degree
  bound $c$ in the link. Restore up to $d$ witnesses after applying
  (1), and take the minimum with the previous link bound.
  Having no original pair in the retained set passes down to every
  restriction. So we can use this improved link bound **at every
  step** of the [spectral recurrence](Exterior-Spectrum.md#recursive-size-bounds),
  starting at ten points with cap 126. At the final step also cap
  by $T_0(m)$.
* For $t=1$ let the pair be $x,z$. The [two parts outside the
  forced sets](Upper-25-Tradeoff.md#using-the-witnesses) are
  four-families on $N=m-2$ points of rank at most $35-d$ in
  dimension $a=7$ after removing up to $d$ witnesses apiece.
  For the part through $x$ missing $z$, at a residual point $y$
  take an original member missing $x,y$. It must contain $z$,
  so there are at most **four** other retained points to hit.
  This gives the same formula for $c$, and likewise in the other
  part. Use (1) plus $d$ in each, in addition to the earlier
  bounds.

When $t\ge2$ keep the previous bounds. As before maximize over
the permissible $t$ and use the unrestricted spectral estimate too.

## Total conflict count

Run `leancap-run python3 -B upper25_balance.py` for the
[replay](upper25_balance.py). After dropping ordinary-centered
Hilton–Milner classes use [the same recurrence over the other
classes](Upper-25-Mass.md#removing-ordinary-centers), now with
the split bounds. Here $m$ ranges from 13 through 25, and $h$
counts marked Hilton–Milner copies.

| Mass | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|
| $h$ at most | 0 | 5 | 6 | 9 |
| Largest sum of deletion costs | 120 | 121 | 95 | 87 |

The exceptional cases $h=6$ at eight and $h=7$ at nine require
a triple center and already give [at least 50 and 88 such
sites](Upper-25-Mass.md#theorem). Subtracting the displayed sums
from 126 gives the theorem.
