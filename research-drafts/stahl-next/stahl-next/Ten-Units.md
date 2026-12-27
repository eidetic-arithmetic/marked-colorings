# Ten units force one fewer Hilton–Milner class

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

In a minimum-mass first failure with ten unit marks and $16\le n\le27$, the total number $u$ of Hilton–Milner classes satisfies **$u\le n-8$**. At most nine copies have marked centers. At order 27 these two bounds exclude the entire ten-unit case.

## Why ten marks still give blocks

Use maximal classes. By [repair](repair.md#one-exception) an HM class centered at a unit $x$ has an all-mark exception $E_x$, with unchanged full palette upon replacing any point by $x$. At a fixed center two exceptions must meet since both are five-subsets of nine points. If different, exchange a point preserving an intersection. The other class would enter the palette. Thus the exception is unique.

If another center $y$ belongs to $E_x$ and the exceptions meet, its class serves $E_x$ and therefore also $E_x-y+x$. This must equal $E_y$. The boundary case is disjoint exceptions. They partition all ten points, so $x\in E_y$. Exchange a point **other than $x$** in $E_y$ for $y$. The class at $x$ now serves the site through $x,y$, although it missed $E_y$. This contradicts the same palette identity. Thus blocks $E_x+x$ with different centers either agree or omit each other's centers.

Let $k$ count marked centers, at most six by [erasure](sink-blocks.md). Each block with $s$ centers uses $6-s$ of the $10-k$ noncenters. Deleting a center and a leaf permits at most three copies there. Deleting two centers in one block permits at most three copies between them. Thus a nonsingleton block has at most one extra copy. Two triple centers in different blocks are impossible by deleting both and a common leaf, since their exceptions lie in eight points. These deletions use the [joint bound](Shared-Crossings.md) or equivalently the [marked-copy count](marked-copies.md).

For $k\le4$ the total is at most $2k+1$. For $k=5$ at most one block has one center since it would use all five noncenters. Hence at most three blocks and at most four extra copies. For $k=6$ every block has at least two centers, so at most three extra copies. This proves nine in every case.

## Deletion with a surviving witness

Use the [mass count](mass-ten.md#the-first-count) with $W=10$. The twelve-point deletion gives $U=u-k\le n-13$, so only $u=n-7,k=6$ needs exclusion. Apply the [profile test](paid-centers.md#replay), the cheap four-set test and the [room test](mass-ten.md#how-many-classes-lose-a-point) with unrestricted companions. The proof of these necessary inequalities uses no lower bound of eleven on mass. The code uses the actual ten for the weight, and $0\le f\le\min(a,10-k)$ for assigned four-leaf classes.

If two unassigned HM classes share a center, include them first in deletions of $2\le i\le U$ unassigned classes. Only $i-1$ points are needed, with at most $\min(i-1,k)$ assigned companions. The repeated-center room test is negative at some step for every surviving profile.

Otherwise write $t$ for the number of repeated marked centers. Delete the $U-t$ ordinary HM centers, then successively the $t$ repeated centers with their companions. At step $h$ at least $h$ surviving HM classes have lost a leaf. Indeed each repeated center has a different, unrepeated center in its block, and the chosen witnesses belong to distinct blocks. This forces the shrinkage charge even if other leaves were already lost. Hence the penalty list is simply $(0,1,\ldots,t)$. All four possibilities $0\le t\le3$ fail the room or sorted-count test. [Replay](ten_ceiling.py) checks respectively 3, 8, 21, 21, 23, 24, 27, 29, 33, 35, 39, 36 candidate rows before these last two tests, in ascending order of $n$.

## Order 27

Run `python3 -B check_ten27.py` alongside the [baseline](ORDER28.md). The [six rows](ten27.txt) begin with inclusive ordinary edge bounds, followed by the same integer prices as at 28. Use $m=17,b=28,z=10,d=0$, case zero, unrestricted trace index five and no branch. The two HM debits are $19p_{HM}+9p_M$. All six-mark exclusions are inactive. At the pair cutoff $r=m=17$ the proof in [the ledger](ORDER28.md) still applies. The low term is zero, shortage can be bounded by zero, and the overlap scale $10\le m-3$ is valid. Ordinary removal caps lie between 16 and 17. The edge count is at most $5b=140$ and the degree excess at most 280.

The intervals partition $[0,140]$. The least integer gap is 121919843 at scale one million. Allowing one further HM class at unchanged prices spoils four rows, including 32–38, where the gap goes from 175214293 to −368142450. This measures the contribution of the new theorem to these particular prices.
