# Local equations for the six-cube replay

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A solution of the [matching cube tests](Matching-Squares.md#an-exact-projection)
with at most 31 marks has **at most four flags in every direction**.
By the [flag cap](Flag-Cap.md#result) it suffices to check cases with
a largest flag set of size five. The nine reduced cases in that rank
all have independently verified RUP derivations.

## Local equations

Use ordinary square sums $c_{ij}=D_jg_i+D_ig_j$ and opposite flags
$r_i=g_i+Bg_i+\delta_i$ as in the [curl formulation](Matching-Squares.md#curl-and-removing-a-flag).
For distinct $i,j,k$ the square sums satisfy
$$
          D_k c_{ij}+D_j c_{ik}+D_i c_{jk}=0 .
$$
This says the sum of the six face bits of each three-dimensional
face is zero. Also
$$
           c_{ij}+Bc_{ij}=D_jr_i+D_ir_j.
$$
Each nonzero $c_{ij}$ requires a marked edge in each direction of
its square, and a nonzero $r_i$ requires both opposite edges marked.

For a corner $x$ and an order $\prec$ of the axes, let $x^{<j}$
flip all axes before $j$, and let $x^{(i,j)}$ flip all axes
strictly between $i,j$. The [ordered row test](Matching-Squares.md#an-odd-sum-for-every-corner-and-order)
then reads
$$
  \sum_j r_j(x^{<j})+\sum_{i\prec j}c_{ij}(x^{(i,j)})=1.
$$
Indeed $a_{ji}=c_{ij}+D_ir_j$. The $D_ir_j$ terms for fixed $j$
telescope, taking the $r_j$ evaluation from $x$ to $x^{<j}$.

These are necessary conditions on the flags, square sums and
marks. The replay uses the local equations directly, without
introducing the individual edge bits. It requires at least one
nonzero bit on the tested rows and adds the exact parity on the
first axis order. It also uses the
[boundary price count](Flag-Cap.md#result) relative to axis zero
and the [two-mark minimum](Checkerboard-Slabs.md#the-bound) in
every direction.

## Replay

The [generator](curl_cases.py) uses the orbit representatives
with largest flag set on axis zero, as in the
[finite reduction](Matching-Squares.md#finite-reduction).
CaDiCaL 2.1.2 and the [ordered RUP checker](square_rup.cpp) give
the following counts.

| Largest flag set | Checked RUP inferences |
|---|---:|
| $(0,1,2,3,4)$ | 86875 |
| $(0,1,2,4,7)$ | 33276 |
| $(0,1,2,4,8)$ | 52736 |
| $(0,1,2,4,9)$ | 52707 |
| $(0,1,2,5,6)$ | 48046 |
| $(0,1,2,5,10)$ | 73385 |
| $(0,1,2,5,11)$ | 34561 |
| $(0,1,2,7,11)$ | 9311 |
| $(0,1,6,7,10)$ | 11264 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B curl_cases.py 5 --checker /tmp/square_rup
~~~

## Four flags when every direction has three marks

With at most 31 marks and at least three in every direction, the
largest flag set has **at most three flags**. For the remaining
rank-four cases add a price test in both slabs along every axis.

For axis $i$ choose $b$ equal to the original flag bit on the
zero side of the next coordinate and zero on the one side.
This chooses one endpoint of each vertical flag. Construct
the projected flags by the
[repair table](Curl-Projection.md#the-repair-table-in-every-dimension),
using $B'=c_{ij}(\bar e)+D_jb(\bar e)$, and keep the original
horizontal marks and the marks required by these flags.
Each projected cube needs at least sixteen marks. A check
may omit the light price constraints only if some projected
direction has at least seven flags. Otherwise the price is
at least twelve and, at equality, every flag count is even
and a flagged direction has no marks outside its flags.

The additional clauses also impose three original marks per
axis and count the total transverse flags in the boundary
inequality $\sum_{i\ne0}(s_i-t_i)\ge|\partial R_0|$.
All eight shapes in rank four give checked derivations.

| Largest flag set | Checked RUP inferences |
|---|---:|
| $(0,1,2,3)$ | 433672 |
| $(0,1,2,4)$ | 593539 |
| $(0,1,2,5)$ | 438408 |
| $(0,1,2,7)$ | 445508 |
| $(0,1,6,7)$ | 269857 |
| $(0,1,6,10)$ | 275076 |
| $(0,3,5,6)$ | 240295 |
| $(0,3,5,9)$ | 212439 |

~~~sh
leancap-run python3 -B curl_cases.py 4 --priced --checker /tmp/square_rup
~~~

## At most two flags when every direction has three marks

In fact with at most 31 marks and at least three in each
direction, **every flag count is at most two**. Retain the
same price tests and fix a largest flag set of size three.
The three orbit representatives give the following independent
derivations, using CaDiCaL 2.1.2 and the same RUP checker.

| Largest flag set | Variables | Clauses | Checked RUP inferences |
|---|---:|---:|---:|
| $(0,1,2)$ | 34787 | 311422 | 2927065 |
| $(0,1,6)$ | 34771 | 311242 | 1255813 |
| $(0,3,5)$ | 34755 | 311058 | 1365104 |

~~~sh
leancap-run python3 -B curl_cases.py 3 --priced --checker /tmp/square_rup
~~~
