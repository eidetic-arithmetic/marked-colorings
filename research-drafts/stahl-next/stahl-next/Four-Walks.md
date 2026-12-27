# Four coordinates force ninety misses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Partially color the five-sets of twelve points with three colors,
properly on disjoint sites. Write $L$ for the number of misses.
A matching retains a site when it contains no pair of the matching.
If **one** perfect matching minimizing the number of retained misses
admits [complementary cube palettes](Cube-Extension.md#cube-palettes)
depending on at most four coordinates, then **$L\ge90$**. Neither
minimality of the palettes nor intersection of the misses is needed.

Indeed [at most three coordinates](Three-Axes.md#a-minimum-cube-using-three-coordinates)
are settled. With exactly four essential coordinates the
[classification and pair prices](Four-Axes.md#counting-the-patterns)
leave five strings under $L\le89$. Here are
[integer certificates](four_walks.txt) for four of them, using
[closed walks and matching comparisons](Three-Axes.md#a-certificate-for-fixed-palettes-in-any-number-of-directions).
Read the columns as $DL\ge T$.

| string | $D$ | $T$ |
|---|---:|---:|
| 0000111254443333 | 10,000 | 890,279 |
| 0001011254434333 | 10,000 | 890,146 |
| 0001012255434333 | 1,000,000 | 89,003,478 |
| 0001514251424333 | 1,000,000 | 89,007,568 |

## Conditioning on a site fixed by the averaging group

For `0015152415242433` use the site $s=\{0,1,2,3,5\}$,
mask $02\mathrm F$ in hexadecimal. It is outside the cube.
The permutations and flips of pairs four and five used in the
averaging fix it pointwise. Its type consists of one site.
Thus we can fix a state or exclude any states there and still
take the minimum over the remaining states in the averaged
inequality. This step needs no symmetry of the coloring.

Flipping the ends of pair zero and interchanging colors 1 and 2
preserves the displayed string and fixes $s$ as a set.
Hence if $s$ has color 1 or 2 we can assume color 1. In all
other cases allow both color 0 and a miss. The two entries of
[the split file](four_split.txt) in that order give

| allowed at $s$ | $D$ | $T$ |
|---|---:|---:|
| 1 | 10,000 | 890,274 |
| 0 or a miss | 1,000 | 89,400 |

Every entry of both tables has $T>89D$, proving the theorem.
The split was found by conditioning the fractional walk relaxation
on a single ordinary event and then using the color symmetry.
The unconditioned relaxation gave about $88.554$ in this case.

## Why the known example needs six coordinates

Consider the [three strict majorities](Odd-Split.md#a-random-embedding)
on disjoint blocks $A,B,C$ of sizes five, three and three, with
spare point $d$. Keep one available majority color at every covered
site. There are $10\cdot3\cdot3=90$ misses. The minimum retained
count over 10,395 matchings is 16, attained 1,080 times by direct
count. Pair types
$$
                    AB,\ AB,\ AC,\ AC,\ Ad,\ BC
$$
give such a matching and account for all of them by relabeling.
Choose the $BC$ pair in nine ways, the partner of $d$ in five
ways, and biject the four remaining points of $A$ with the
other four points in $4!$ ways.

In the displayed pair order take the first letter as bit zero.
For direction $i$ in order from zero choose respectively
$x=5,5,9,5,5,5$ in bit-mask order. At both vertex $x$ and the
opposite of $x\oplus2^i$ there is an incident site having the
same unique majority color, respectively $B,A,A,A,A,B$.
Thus this color is forced at $x$ and forbidden at $x\oplus2^i$.
All six directions are essential for every choice among
overlapping majorities and every complementary enlargement.
The four-coordinate bound does not settle the general problem.

## Replay

Run `python3 -B four_walks.py` with assertions enabled. The
[checker](four_walks.py) enumerates the four-coordinate classes,
verifies the 40 pair certificates and six further entries, and
checks the example. It uses [the integer verifier](axis_walks.py)
with an additional check that each conditioned type has size one.
The [file conventions](Three-Axes.md#replay-and-discovery)
are unchanged.
