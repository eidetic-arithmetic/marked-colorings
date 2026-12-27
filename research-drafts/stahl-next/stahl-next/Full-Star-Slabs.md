# Full stars in a five-cube slab

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A full star is a vertex with every incident edge marked. In
the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the five-cube, a full star gives at least **18 marks**.
If every direction has at most six flags, the
[price](Flag-Price.md#the-five-dimensional-price) is at least
**13**, and at least **14** if every flag count is even.
Under the same six-flag cap in every direction, price thirteen
requires at least **20 marks** and a flag meeting the specified
full star.

Place the full star at the origin by translation. Use the
[local curl equations](Local-Curl.md#local-equations) in
dimension five, and sort the sizes of the direction flag
sets by permuting axes. To check at most 17 marks, flag
counts seven and eight can already be excluded. Seven
flags require at least fourteen marks in their own
direction and four transverse marks by their singleton
complement in the folded four-cube. Eight flags fill
one direction with sixteen marks, and the full star
uses a mark in each of the four other directions.

For price twelve, the [price equality theorem](Flag-Equality.md#theorem)
gives even flag counts and no extra mark on a flagged axis.
The mark budget is even, at least sixteen and at most 24.
For price thirteen with even counts the budget is odd
between 17 and 25. The [generator](full_star_slabs.py)
checks these cases with the original local curl supports
and row parity. For arbitrary parities it checks budgets
18 and 19 separately. For a full star untouched by flags
it sets all five flag bits at the origin to zero and
imposes price at most thirteen directly. Here $2T\le m$
gives $m\le26$.

| Marks | Price | Checked RUP inferences |
|---:|---:|---:|
| at most 17 | any | 133602 |
| 16 | 12 | 2832 |
| 18 | 12 | 2459 |
| 20 | 12 | 2911 |
| 22 | 12 | 3174 |
| 24 | 12 | 5971 |
| 17 | 13, even flags | 26375 |
| 19 | 13, even flags | 35482 |
| 21 | 13, even flags | 62492 |
| 23 | 13, even flags | 60203 |
| 25 | 13, even flags | 41354 |
| 18 | 13, arbitrary parities | 175669 |
| 19 | 13, arbitrary parities | 150069 |
| at most 26 | at most 13, unflagged star | 83497 |

The derivations were checked independently with CaDiCaL 2.1.2.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B full_star_slabs.py --checker /tmp/square_rup
~~~

## Two more slab patterns

With at most six flags per direction, two full stars
at distance four require at least 21 marks. Also, a
slab with 18 marks and price at most fourteen cannot
have three flags incident to a specified full star.
The [pattern generator](star_slab_patterns.py) fixes
the first tip at zero. In the first case it fixes the
other tip at binary `01111` and sorts the flag counts
only within subsets of axes preserving both tips.
In the second case it requires three flag bits at zero.
The independent checker verified 55661 and 119672
RUP inferences respectively.

The same generator also excludes 19 marks at price at most
fifteen with at least three flags incident to a full star and
at least one flag away from it. It adds the disjunction of
the flags away from the origin. This third check gave 189,135
RUP inferences.

~~~sh
leancap-run python3 -B star_slab_patterns.py --checker /tmp/square_rup
~~~

## The unrestricted price

A full star still has price at least twelve when a direction
has seven or eight flags. Eight flags pay eight units and
the other four directions each pay at least one. With seven
flags, the boundary of that flag set is the star of its one
missing vertex in the folded four-cube. Price eleven would
require precisely one unit in each of the other directions,
all in that direction's group on the boundary. The full
star cannot have its edge in the missing folded position of
the seven-flag axis because price eleven permits no extra
mark in that axis. From any other folded position there is
at most one direction leading to the missing vertex, so the
full star cannot supply a mark in all four required groups.

## Two six-cube consequences

In a [light projection](Light-Slabs.md#result), each slab
with an original full star has price at least thirteen.
If both projected flag parities are even, any slab with a
full star pays at least fourteen. This applies to a
zero-flag six-cube projected with zero vertical bits when
the other slab pays twelve, since the two slabs then have
the same flag sets.

In particular suppose one original full star is present,
all flags vanish, and the total number of six-cube marks
is 32. Projections are light because seven new flags would
require fourteen vertical marks, fourteen marks in the
flagged projected direction, and at least two in each
other original direction. If an axis had seven marks,
the combined projected price would be at most 25. One
slab must pay thirteen and the other twelve. The latter
forces even flag counts in both slabs, so the star requires
fourteen in its own slab. An axis with more than seven
marks is excluded already by the unconditional sum of
thirteen and twelve. Thus all original sizes are at most
six in this case.

For the [weighted question](Exclusive-Flags.md#three-sufficient-cube-inequalities),
write $a=|A|$ and $e(A)$ for the internal edges of $A$.
The star marks number $6a-e(A)$. The opposite external
condition requires at least $\lceil a/2\rceil$ other marks.
For $a=9$ the maximum internal edge count is 13, giving
$m\ge46=31+5a/3$. For $10\le a\le32$ the bound
$e(A)\le(a/2)\log_2 a$ likewise gives $m\ge31+5a/3$.
Thus the third weighted inequality is automatic for
$a\ge9$.
