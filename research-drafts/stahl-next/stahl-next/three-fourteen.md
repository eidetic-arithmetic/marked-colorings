# Three marked points at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On fourteen points with nonnegative integer weights supported on
three designated points $X$ (zeros allowed), the price of $1+e(S)$ on
five-sets is **$6+W$**. Here $e(S)$ is the weight in the site
and $W$ is the total. An ordinary coloring and one star per
unit attain this price.

Suppose $5+W$ names suffice. Choose one name per site avoiding
$X$. Write $U$ for the eleven points outside $X$. By the
[component theorem](chain-eleven.md#consequence-for-three-marks-at-fourteen)
some eight points $D\subset U$ see four names $C$. By the
[seven-point theorem](seven-traces.md#theorem) every seven
points of $U$ see at most three. Every nine ordinary points see
at most four by the demand on the complementary site.

Number the points from 0 through 13, putting $D$ first and $X$
last. Write $H=U-D$ and $O=H\cup X$. Keep only the chosen
names at ordinary sites. Record a symbol at each site as in the
[outside-pair argument](eight-traces.md#a-forbidden-pattern-for-any-support).
Use one of the available names in $C=\{0,1,2,3\}$, or symbol
4 when none is available. Thus 4 means an exception. The other
names in the actual marked palettes still count towards demand.

## Five cases

For any pair $R\subset O$ the word at $R$ records the symbols on
$(O-R)+i$ in order over $i\in D$. By the [linear forest for six
triples](eight-traces.md#a-word-on-seven-positions) one of these
cases applies, after permuting the points in each of $D,H,X$
and permuting $C$.

| Case | $R$ | Required word | Further requirement |
|---|---|---|---|
| 53A | $8,9$ | `00000111` | All three ordinary outside pairs have full words |
| 44A | $8,9$ | `00001111` | All three ordinary outside pairs have full words |
| 511 | $8,11$ | `0000012?` | None |
| 52 | $8,11$ | `0000011?` | None |
| 43 | $8,11$ | `0000111?` | None |

The question mark allows every symbol. The cases can overlap.
In particular the last three tests do not assume that any other
pair has an exception.

## Recording disjointness on seven-sets

For sets of sizes five through seven on the whole ground and
sizes eight and nine on $U$, record each of the five symbols
present on a site inside the set, with **one qualification**.
For symbol 4 the witnessing site must contain *all* the marked
points of the set. Propagate each symbol to immediate supersets,
adding only ordinary points for symbol 4.

Forbid a common symbol on complementary seven-sets. For a real
name this is disjointness. For 4 the witnesses would be disjoint
exceptions together containing all three marks. Their combined
demand would be $W+2$, exceeding the $W+1$ names outside $C$.

At each site require exactly one symbol. Forbid 4 with at least
four points from $D$. Require each real name to occur at a site
inside $D$. The bounds on ordinary seven- and nine-sets apply
to the recorded symbols too, since replacing several names by 4
can only reduce their count.

## Further input rules

* Flag a triple of $U$ if its eight-point complement sees four
  actual names. Four recorded symbols there force the flag.
  Flag each pair of $U$ at levels two and three if its degree in
  the flagged triples reaches the indicated level. In a flagged
  triple one pair at level three forbids either other pair at
  level two by [ordinary exchanges](seven-traces.md#exchanges-from-eight-points).
* Record each real letter used by each word. If all positions
  are real then at most two letters occur, by [deleting two
  points](eight-traces.md#a-forbidden-pattern-for-any-support).
  If the word for $R$ has real letter $c$ at $i$, then for
  $h\in R\cap H$ forbid $c$ on $(D-i)+h$ by disjointness.
* For each ordering $a,b,c$ of $H$ and distinct $i,j\in D$,
  prescribe the path $i,a,b,c,j$. The [stable pair](eight-traces.md#a-word-on-seven-positions)
  gives at least one exception of the following forms. Take
  $a,c$ with a triple of $D$ avoiding $i,j$, or $b$ and a
  mark with any triple, or $a$ and a mark with a triple
  avoiding $i$. This is a single disjunction for each path.

## Replay

Run the following from this directory with assertions enabled.

```bash
leancap-run python3 -B local_thirteen.py
leancap-run python3 -B chain_eleven.py
leancap-run bash replay-seven-traces.sh
leancap-run python3 -B six_triples.py
leancap-run python3 -B three_fourteen.py
```

The last [checker](three_fourteen.py) builds the allowed inputs
from the rules above and checks the five [propagation proofs](local-thirteen.md#certificate-specification).
Variable numbers start at one. First come the rows of sizes five
through nine, in that order and lexicographically within each
size, with symbols 0 through 4 at each row. Then come the
ordinary triple flags, the ordinary pairs with degree levels
two and three for each, and the outside pairs with letters 0
through 3 for each, again lexicographically. Only implications
needed in the proofs are encoded. Every genuine palette assigns
the variables their stated meanings and satisfies all inputs.

| Case | Input clauses used | Checked additions |
|---|---:|---:|
| 53A | 14,136 | 728 |
| 44A | 20,060 | 2,470 |
| 511 | 10,794 | 184 |
| 52 | 98,670 | 19,058 |
| 43 | 135,288 | 48,975 |

Each proof ends with the empty clause. No solver is required
for the replay. This proves the theorem.
