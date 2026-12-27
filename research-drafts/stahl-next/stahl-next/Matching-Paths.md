# One change for an arbitrary coloring on a fixed matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Three conclusions

Color the $m$-sets of $2m$ points with two colors. Call a start
successful when a shortest Johnson path from it to its complement
has at most one change. Fix **any** partition of the points into
pairs. A transversal chooses one point of each pair.

1. For $1\le m\le6$ there is a successful transversal. In fact
   one may insist that **at every step at most one pair is full**.
   Then at most one pair is empty, and colors farther from the
   transversals are irrelevant.
2. For $1\le m\le5$ the sharp lower bound for the proportion of
   transversals that are successful, allowing the entire layer,
   is $\binom{2t}{t}/4^t$ with $t=\lfloor m/2\rfloor$. The formula
   fails for $m=6$, even with checkerboard colors on the transversals.
3. Suppose complementary sets always have opposite colors. For
   $1\le m\le7$ **every** shortest path to a complement contains
   a successful start. In particular every circular ordering has
   a successful interval of size $m$, giving proportion at least
   $1/m$ on the whole layer by averaging. The successful path
   from this interval may use a different order. In large ranks
   the [spiral construction](Spiral-Starts.md#linear-cost-along-a-prescribed-geodesic)
   gives linear cost on an entire prescribed path.

The matching conclusion in 1 and the count in 2 have **no**
complement or polynomial hypothesis. In the antipodal problem at
seven pairs, 1 also allows one to prescribe a pair to exchange
last. Fix a singleton on that pair and apply 1 on the remaining
six pairs. Append the last exchange. The number of changes is
odd and at most two.

## The sharp counts and a counterexample

For the upper example choose a set $A$ meeting $2t$ of the pairs
once each and no others. Use $|X\cap A|\bmod 2$. Complementary
sets have the same color, so a successful route must preserve
$|X\cap A|$ at every step. This requires $|X\cap A|=t$ and
suffices by matching departures in $A$ to arrivals in $A$ and
likewise outside $A$. This gives the stated fraction.

At six pairs [a coloring on four triples](nine_starts.py) has
**18** successful transversals out of 64, below the predicted 20.
Divide the first three pairs into their first and second choices,
then do the same for the remaining three pairs. Color by the counts
in the four resulting triples. In lexicographic order on quadruples
in $\{0,1,2,3\}^4$ summing to six the color word is

~~~
10011010101000101011101011010001000101101101
~~~

On transversals the color is one plus the number of second choices
modulo two. The direct check starts at each transversal and propagates
same-color steps using a departure and an arrival not yet used.
After six steps the only possible site is the complement.
The successful starts choose the second point three times in all,
once or twice in the first three pairs.

## A common finite test

The [generator](matching_paths.py) uses one color bit $c(U)$ at
each allowed site $U$. From a start $X$ put an arrow $V\to U$
when $U$ is obtained from $V$ by dropping a member of $V\cap X$
and adding a point outside $V\cup X$. Let $R_X(U)$ mean there is
a monochromatic path along arrows from $X$ to $U$. Require
$R_X(X)$, and for each arrow require
$$
     R_X(V)\ \land\ [c(V)=c(U)]\quad\Longrightarrow\quad R_X(U).
$$
These forward implications suffice. For each arrow
$$
                R_X(V)\land R_{X^c}(U)                         \tag{1}
$$
witnesses success by joining the paths across that arrow. Conversely
any successful path gives (1) at its unique change, or at any
step in the monochromatic case. One orientation per pair of
starts suffices here by reversal.

* For 1 keep only the sites with at most one full pair and
  forbid (1) throughout, also forbidding $R_X(X^c)$.
* For 2 use a variable for each complementary pair of transversals.
  Force it whenever (1) holds. Bound the number of true variables
  by one less than $2^{m-1}\binom{2t}{t}/4^t$. The count uses
  [merging two lists of lower bounds](square_cases.py), where
  $i$ true on the left and $j$ on the right force the output at
  $i+j$ up to the first forbidden count. Fix the all-zero
  transversal to fail by swapping points within pairs, possible
  in any counterexample.
* For 3 number the pairs in order of exchange on the given path.
  Label the initial choices zero. The $m$ starts flip successive
  prefixes of lengths $0,\ldots,m-1$. Require complementary
  colors at opposite sites. Now $R_{X^c}(U)$ can be read as
  $R_X(U^c)$, by complementation. Forbid (1) at these $m$ starts.

In all tests exchange colors to make the all-zero transversal
positive. In 1 and 2 permute pairs to sort its single-flip
neighbors by color. A counterexample with these normalizations
would satisfy the clauses by using actual reachability.

## Replay

Compile the [ordered RUP checker](square_rup.cpp) and run from
this directory with CaDiCaL on the path.

~~~sh
g++ -O3 -std=c++17 square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B matching_paths.py thin 6 --checker /tmp/square_rup
leancap-run python3 -B matching_paths.py density 5 --checker /tmp/square_rup
leancap-run python3 -B matching_paths.py circle 7 --checker /tmp/square_rup
python3 -B nine_starts.py
~~~

The last dimensions of the three tests have the following counts.

| Test | Variables | Clauses | Checked RUP inferences |
|---|---:|---:|---:|
| One full pair | 35,360 | 645,254 | 151,627 |
| Proportion | 8,382 | 140,164 | 50,825 |
| Circular order | 27,456 | 957,668 | 478,957 |
