# Alternation for a single rainbow profile

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Take a proper four-coloring of the five-sets of twelve points.
Suppose every four-set seeing all four colors among its eight
extensions has profile $4211$. **Every color occurs on at least
90 five-sets.** This applies to each of the three ordinary
colors and to intersecting misses given the fourth color.

Call such a four-set rainbow, and the color occurring four times
its large color. Use the [rainbow transitions](Separated-Four.md#the-test).
The finite step below establishes the following dichotomy at
**every** rainbow member $A$. Either there are already 90 sites
of each color, or **the neighbors of $A$ have a common large
color different from the large color of $A$**.

Consequently a count below 90 makes the large colors alternate
between two distinct values along any walk. This excludes an
odd cycle, contradicting the
[existence of a path to a reversal](rainbow-pairs.md#theorem).
Indeed the two sides of the initial pair are adjacent, and
changing one side while keeping the other gives a two-step
walk between the old and new sides. Following the first side
until it is the second gives the required even walk between
adjacent vertices.

## The finite dichotomy

Use [the word construction](Limited-Rainbows.md#a-word-for-each-interior-point)
at an arbitrary $A$, taking its exterior parts of sizes
$4,2,1,1$ in the colors $0,1,2,3$. For each of eight choices
$t$ of representatives, the opposite neighbor $B_t$ already
has one occurrence of each color on the representatives.
The four words $f_x(t)$ for $x\in A$ give its four other
extensions. Thus a column of the four words must consist of
three equal entries and one other, and its majority is the
large color of $B_t$. The alternating alternative holds exactly
when this majority is constant and nonzero.

The [checker](rainbow_4211.cpp) uses the word generation,
symmetries, singleton propagation and binary counts of the
[limited profile checker](limited_rainbows.cpp). Here is the
change to the profile test. If all four colors have been fixed
at least once, the sorted partial multiplicities must fit
**coordinatewise** under $(4,2,1,1)$. During the word search
test this at all eight $B_t$ before and after propagating a
new word. After all four words, accept the alternating
alternative immediately when it holds.

For every remaining quadruple apply the profile test at all
four-sets. Delete a candidate color at a site whenever fixing
it would fail this test, including when this would be the
first occurrence of a fourth color. Propagate singletons and
iterate. An empty list or an odd cycle on sites with the same
binary list is impossible. For each color count its forced
sites plus the smaller side of every connected component on
a common binary list containing that color. If any bound
remains below 90, branch on one unresolved site and repeat
for every remaining option. There is no cutoff. A completed
coloring with a smaller count would fail the assertion that
a branching site exists.

## Replay

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra rainbow_4211.cpp -o /tmp/verify4211
leancap-run /tmp/verify4211
~~~

There are 546 words and 96 symmetries, and the nonempty
prefix counts are $36,3075,118885,35153$. Of the full
quadruples 217 give the alternating alternative immediately.
The other 34,936 take 77,286 recursive calls in all, including
their starting nodes. The largest tree has 3,313 calls.
