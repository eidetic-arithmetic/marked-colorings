# Pairs of marks and paths through ordinary centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 31 cannot be a first failure of the rank-five residue-four
formula. In a [minimum-mass first failure](heavy.md#theorem),
[the four-mark theorem](four-marks.md#theorem) and the
[rainbow ordering bound](rainbow-greedy.md#result) require
at least six marks here. The [preliminary prices](five.md#single-demand-certificates)
leave **19 profiles**. For $d=W-z=0,1,2,3,4$ the support $z$
runs from six through $11,10,9,8,6$ respectively.

Run `leancap-run python3 -B thirtyone.py`. The [212 rows](thirtyone.txt)
have least margin **6,046,312** at scale $S=10^6$, with six unit
marks in exception case 5, no trace test and 37 to 40 ordinary
edges. The [checker](thirtyone.py) uses only integer arithmetic.
It combines the [order-32 calculation](thirtytwo.md#replay) with
[two paths](ordinary-paths.md#two-paths), a sharper classification
of exceptions and the [triple counts](paired-marks.md#result)
through a pair of unit marks.

## Class prices

Take $m=31-z$ and $b=31-9+W$. Use the
[exception cases](thirtytwo.md#six-marks) and the
[trace cases](thirtytwo.md#hiding-classes-on-a-cycle) at order 32,
with these changes.

* With six marks and $d\le1$ choose the saving as in
  [the six-mark choice](ordinary-paths.md#a-choice-at-six-marks).
  Thus if case 2 is unavailable one can omit $M_{44}$ in
  cases 3 through 6.
* Split $M_{40}$ into the [two alternatives](ordinary-paths.md#four-leaves-at-a-mark).
  In the absent case use only the marked price for the unforced
  part and no ordinary deletion charge. In the other case use
  $31-5=26$ as the entire unforced allowance, still with at most
  $m-4$ ordinary members. The ban on quadruples in trace case 2
  acts only on the latter alternative.
* Subtract a price per absent class and $1/D$ of that price
  per $O_{53}$, using $D$ from [the path bound](ordinary-paths.md#two-paths).
  Deduct the price times $b-(m-8)$ from the required bill.
  The path bound holds in every trace case.
* For $z=6,7$ with $d\le1$, use a discount on $M_{55}$ with
  [limit three](ordinary-paths.md#counting-classes-at-marked-centers).
  Count every $M_{4k}$ crossing group at a unit when $d=1$
  because a sole nonunit cannot satisfy
  [one-trace repair](repair.md#exceptions-through-a-common-trace).
  The other crossing-group charges still use the guaranteed
  count among $z-d$ selected units.
* Use the [three closing prices](ordinary-paths.md#triangles-by-number-of-marked-leaves)
  for the ordinary graph. The old single closing price is zero.

## Individual marks and pairs

The [pair calculation](paired-marks.md#linking-the-two-marks-to-their-individual-layers)
is used only when all weights are units. Add the minimum (5)
once per pair and charge the class bills in that proof, including
the last term of (4). Use zero pair prices on the other profiles.
The maximum unforced marked price becomes
$$
             \max\{Y_1+\sum w,\ Y_2+J,\ Y_3,\ Y_4,\ Y_5\}\le S ,
$$
where $(L',w)$ are the [single-mark rates and weights](thirtythree.md#replay).
At a mark with $r$ crossing entries add
$$
                  (z-1)\left[H(r-10)_++\tfrac L2(8-r)_+\right]
$$
to the rebate being maximized. This uses the two comparisons
of the individual layers with the pair layers. Truncating
[group lists](thirtyfive.md#identical-singleton-groups) at the
first prefix exceeding $m$ remains valid. For group size $j$ the
checker requires $p_j+(z-1)Hj\le Y_1 L_{m+1}(j)$, so the linear
excess bound pays for every further group including its
extra price. The old breakpoints in the ordinary edge count
at a mark suffice since the new terms depend only on the list.

In exception case 2 take the unrestricted maximum rebate at one
unit, and the maximum excluding groups of size four at the others,
by [concentration at the Hilton–Milner center](ordinary-paths.md#a-choice-at-six-marks).

## The common ordinary graph

Split the range of $X=\sum_i(\deg_G i-6)_+$ into intervals
$[l_x,u_x]$, using $u_x$ in the two-mark calculation. Use lower
and upper multipliers $\alpha,\beta$ for $X$. Add
$\alpha l_x-\beta u_x$ to the requirement and keep
$(\beta-\alpha)X$ in the graph expression. The
quantity bounded below by the [nonneighbor recursion](thirtyfour.md#a-recursion-on-nonneighbors)
is
$$
 S I_5 + P E + a T - (z-d)h \sum_i(4-d_i)_+
 - (z-d)\left(\sum wL'\right)\sum_i(d_i-4)_+ +(\beta-\alpha)X ,
$$
where $d_i$ is the ordinary degree, $T$ counts triangles,
$h$ is the degree shortfall price and $a$ the triangle price.
All three degree terms are local, so add them at each degree
before taking the minimum.

## Replay

The row header is $z,d$, exception case, trace case, $l_x,u_x$
and the lower and upper ordinary edge bounds. At each profile
and exception case require trace case 5 alone or all five
trace cases 0 through 4. Check full interval coverage for $X$
and, within each interval, for ordinary edges, using
$X\le2E\le10b$.

Keep the first 34 prices of the [order-32 format](thirtytwo.md#replay),
including the zero single closing price. Next come the path
discount, the marked Hilton–Milner discount, three closing prices
in order $1,2,3$, the six pair prices $Q,R,E,J,H,L$ in (5) and
$\alpha,\beta$. Finish with the single-mark rates, deletion prices
and ordinary graph triples in the earlier format. Round down
requirements and round up upper bills, including rebates.
A positive excess of the required bill over $b$ times the largest
allowed class bill gives the contradiction.
