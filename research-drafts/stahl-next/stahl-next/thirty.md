# Counting colors on the one-mark and two-mark layers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 30 cannot be a first failure of the rank-five residue-four
formula. Take a [minimum-mass first failure](heavy.md#theorem) on
$n=30$ points with total mass $W$, supported on $z$ marks. The
budget is $b=n-9+W$ colors. The [four-mark theorem](four-marks.md#theorem)
and the [rainbow pair bound](rainbow-greedy.md#result) give
$z\ge6$. After [the preliminary prices](five.md#single-demand-certificates)
there are **20 profiles**. For $d=W-z=0,1,2,3,4$ we need $6\le z$
through $11,10,9,8,7$ respectively. Put $m=n-z$.

Use the [class bills at order 31](thirtyone.md#class-prices)
at the new $n$. Keep the [ordinary graph](thirtyone.md#the-common-ordinary-graph),
[ordinary restriction and deletion prices](thirtytwo.md#the-ordinary-part-of-a-class)
and [cycle tests](thirtytwo.md#hiding-classes-on-a-cycle).
Several improvements work together. We count distinct colors on
ordinary four-sets and triples. We also keep track of which marks
can be centers of four-leaf classes, and which pairs of marks
can be served together by such a class.

## The single marks

Select $u=z-d$ units, including all units if $d\le1$.
Use the [bound on edge colors](colored-edges.md#a-single-marked-point)
at each of them. For each term $(L,B,A,w)$ add $w$ to the price
of an unforced membership at a selected unit and use $wL$ in
the coefficient on the total degree excess above four as
[before](thirtyone.md#the-common-ordinary-graph). At each selected
unit with $r$ crossing entries subtract $w$ times
[the reserve in (1)](colored-edges.md#result) from the rebate.
Thus for a class with $e$ ordinary edges and groups at $g$ marks
put
$$
 C_e=\mathbf1_{e>0}\sum w(B+eA),\qquad
 a=\max(0,g-d).
$$
Use $a=g$ for a marked center with at least four leaves when
$d=1$, by [one-trace repair](repair.md#exceptions-through-a-common-trace).
The class pays $(u-a)C_e-a p_j$ for these color and group terms,
with $j$ the common size of its groups. Indeed $a$ is a lower
bound on the number of its groups at selected marks. Omit the
group term when $a=0$.

For $d=1$ count also the forced sites with just the double mark.
With a price $0\le Z\le Y_1$, subtract $3Z\binom m4$ from the
requirement. We can now deduct $Z$ per such forced site from
the class bills. This uses the original price $Y_1-Z$ for
demand three at these sites, keeping the upper price $Y_1$ on
unforced memberships. There is no unit rebate at this mark.

Without a group at the double the number forced there is
$$
 N_e=\begin{cases}
 \binom{m-1}3-\binom{m-1-e}3 &\text{ordinary center},\\
 e\binom{m-2}2-2(m-3)\mathbf1_{e=3} &\text{otherwise}.
 \end{cases}
$$
These count four-sets containing an ordinary transversal edge.
With a group at the double use $L_{m+1}(j)$, the number of
four-sets meeting its group. If $a=g$ deduct $ZN_e$. Otherwise
$g=a+1$ and we can deduct
$$
                 \min\{ZL_{m+1}(j),\ ZN_e+p_j+C_e\}.
$$
In the second alternative all $g$ groups are at units, giving
one additional group discount and one fewer color charge.

Use the [bounds on marked Hilton–Milner copies](marked-copies.md#result)
at $d\le1$ and $6\le z\le9$. At $d\le1$ allow a group of size
four at at most $z-4$ of the selected units by
[erasure down to three marks](unit-columns.md#erasure-down-to-three-marks).
Such a group comes only from $M_{40}$. No larger group occurs
by [repair](repair.md#one-exception).

## Six unit marks

For $z=6,d=1$ keep the [previous cases](thirtytwo.md#six-marks).
At both $d=0$ and $d=1$ use the
[choice of saving](ordinary-paths.md#a-choice-at-six-marks).
In case 2 a marked Hilton–Milner class exists. Only its center can
have a group of size four. In all other cases omit $M_{44}$.

Now let $z=6,d=0$, with marks $B$. In the absence of a marked
Hilton–Milner class choose a two-element set $H$ containing
**every** marked center with four leaves. This is possible by
[the six-mark trace bound](unit-columns.md#six-marks). Write $s$
for the number of pure exceptions split between two ordinary
centers. Retain [cases 4, 5 and 6](thirtyfive.md#the-cases) for
$s\ge2$. Divide the old case 3 as follows.

* Case 7 has $s=0$.
* With $s=1$ write $E_i=B-i$ for the split exception. Use case 3
  if $H$ can include $i$, and choose it that way. Use case 8
  otherwise.

In all three cases there are at most four primary pure classes
and at most four second copies. Use the
[identical-group price](thirtyfive.md#identical-singleton-groups)
on every nonsplit second copy, allowing four designated pairs
at each mark. In case 3 use the lower bounds of one primary
pure class and one split. In case 8 we can omit $M_{42},M_{43}$.

To prove the last assertion let $x,x'$ be the ordinary centers
of the two split classes. Every other class serving $E_i$ must
serve both $E_i-v+x$ and $E_i-v+x'$ for every $v\in E_i$. In
[the exchange inclusion](thirtyfive.md#four-distinct-intersecting-exceptions)
the opposite split copy already accounts for the only possible
missing name. No mixed $M_{tk}$ with $0<k<t$ can have a transversal
pair inside $E_i$. Exchange its center. The two resulting sites
would both have to contain every ordinary leaf, yet their
intersection has no ordinary point. Nor can $D_2$ have its
marked pair there. Exchanging one endpoint would require its
ordinary vertex to equal both $x$ and $x'$. In particular a
center of $M_{42}$ or $M_{43}$ would have to be $i$, which
proves the omission in case 8.

## The two-mark price

Only use this calculation for $d=0$. At each pair of marks
use $q,r,e$ for the number of fixed payments, the total group
size and the number of remaining ordinary edges in
[the pair setup](paired-marks.md#result). At each mark $a$ let
$r_a$ count its individual crossing entries, $c_{4a}$ the
groups of size four and $l_{ab}$ the entries suppressed by a
fixed payment at $ab$. Write $R_j(t)=(t-j)_+$.

Use the improved deficit, waste and discount $Z',V_0,K$ in
[the two bounds](pair-overlap.md#pricing-the-two-bounds).
Over the same ranges as in the pair setup, take the minimum of
$$
\begin{aligned}
 &Qq+Rr+Ee+PZ'-\rho K+Y_2 V_0\\
 &\quad+\sum_{j=9}^{11}h_j R_{2j}(r)+\ell(9-r)_+
            -a_2 R_1(q)-a_3 R_2(q).
\end{aligned}                                                  \tag{1}
$$
Use $\rho\le P$ and $15\rho\le R$. At $r>m$ use $m$ in the
minimum. On an ordinary edge interval $[l,u]$ take
$(l-4r)_+\le e\le u$ when $r<m$, and $0\le e\le u$ at $r=m$
to allow for truncation.

For $Q,R,E$ use the [class totals](paired-marks.md#linking-the-two-marks-to-their-individual-layers).
Deduct $\rho$ times the [sum of the group discounts](pair-overlap.md#several-hits-of-one-color)
from each class bill. The $P$ price is on unforced two-mark
memberships, so the maximum price on a marked unforced member
is $\max(Y_1+\sum w,Y_2+P,Y_3,Y_4,Y_5)\le S$.
For the high terms use $r\le r_a+r_b$, adding
$(z-1)\sum_j h_j R_j(r_a)$ to the unit rebate at $a$.

For the low term note that $M_{40}$ contributes its group in
full at every pair through its center, with no group of the
same class at the other endpoint. Thus
$$
 2r\ge r_a+4c_{4a}-l_{ab}+r_b+4c_{4b}-l_{ba}.
$$
Indeed count the remaining entries at both ends, with at most
two counts per entry, and the size-four groups twice. This gives
$$
 \sum_{a<b}(9-r_{ab})_+
 \le \frac{z-1}2\sum_a(9-r_a-4c_{4a})_+
          +\tfrac12\sum_{a\ne b}l_{ab}.
$$
Charge the first sum in the rebate and the second to the
[classes forcing pairs](paired-marks.md#linking-the-two-marks-to-their-individual-layers).

Use $a_2,a_3$ only at $z\le9$. By
[repetition on pairs](marked-copies.md#repetition-on-pairs-of-units)
deduct $5a_2+5a_3$ per marked Hilton–Milner class and
$5(z-5)(a_2+2a_3)$ from the requirement. At $z=7$ use instead
$5a_2+a_3$ and $9a_2+2a_3$. These signs follow by bounding
the two negative terms in (1) **above** in the sum of the
pair bills.

## Pairs inside a subset

Still with six unit marks, use a further price on pairs inside
a set $L$ in these cases.

| Case | Set $L$ | $\delta$ |
|---|---|---:|
| 2 | All marks except the marked Hilton–Milner center | 0 |
| 3 | $E_i$ | 2 |
| 7, 8 | $B\setminus H$ | 0 |

For these pairs add $Q_Lq+h_L R_{20-\delta}(r)$ before taking
the minimum in (1). In case 3, $r_{ab}\le r_a+r_b-2$ for pairs
in $E_i$, since each split color gives the same singleton
at both ends and it enters the pair list only once. Thus the
high price is covered by adding $(|L|-1)h_L R_{10}(r_a)$ to
the unit rebate at $a\in L$. For $Q_L$ charge all the usual
fixed payments, with the following omissions.

* In case 2 omit marked Hilton–Milner classes.
* In case 3 omit mixed marked stars and $D_2$ by the exchange
  proof above.
* In cases 7 and 8 omit all four-leaf marked stars since their
  centers lie in $H$.

In cases 3, 7 and 8 deduct $s_{4-k}$ on every $M_{4k}$ with
$1\le k\le3$. Pay for this by adding $s_j$ to the price of
**every** group of size $j\le3$ at marks of $H$. In case 3
one mark belongs to $H$ alone and one to $H\cap L$. The other
four are in $L$ alone and have no size-four groups. In cases
7 and 8 the two marks in $H$ are outside $L$. These distinctions
determine the separate maxima in [the rebate](overlap_prices.py).

Keep [the identical-group calculation](thirtyfive.md#identical-singleton-groups)
and the [endpoint gains](thirtysix.md#disjoint-groups-and-individual-endpoints)
with all prices for a list applied **before** taking its maximum.
For sizes $j=1,\ldots,4$ require, with $s_4=0$,
$$
 p_j+s_j+j\big((z-1)\sum h_i+(|L|-1)_+h_L\big)
 \ \le\ Y_1 L_{m+1}(j).
$$
Use zero for missing terms. This pays for every group beyond
the first prefix of size exceeding $m$, by the same linear
excess bound as before. The low term cannot increase there,
and the full allowance for repeated singleton groups is
already included.

## Replay

Run `leancap-run python3 -B thirty.py`. The [698 rows](thirty.txt)
cover all 20 profiles. The least margin at scale $S=10^6$ is
**2,364,734**, for six unit marks, exception case 7, trace case 2,
the entire degree range and 52 to 54 ordinary edges.

Use the [order-31 header and interval test](thirtyone.md#replay).
The first 47 prices are unchanged except that the old low pair
price is replaced by the discount $Z$ at the double. Next come
$s_1,s_2,s_3,h_9,h_{11},\ell,\rho,a_2,a_3,Q_L,h_L$, with $h_{10}$
already in the old high price. Finish with a count and that many
quadruples $(L,B,A,w)$, then a count and the
[deletion quadruples](thirtytwo.md#replay), then the graph triples.

The [checker](thirty.py) and [unit and pair routines](overlap_prices.py)
use only integer arithmetic. In the pair minimum one can stop
increasing $e$ once the price without the deficit and waste,
less $15\rho r$, is already at least the current minimum for
both types of pair. This lower bound is nondecreasing in $e$.
Upper bills, including rebates, round up and requirements round
down. Every required total exceeds $b$ times the maximum class bill.
