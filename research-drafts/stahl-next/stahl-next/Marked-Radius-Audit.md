# The rank-four loss bound with one or two mark units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The marked all-point use of `separated(n,w,0)` in the original reduction gives zero credit to forced memberships on a nonindependent site. When the site has multiple units of demand, distinct forced colors can supply more than the first unit. The ordinary-point use of the calculation is valid, because the chosen sites have demand one. Here we keep that use and close the resulting one- and two-unit branches of the 27-loss theorem. The argument uses the exact two-saving bound of 70 with arbitrary marks. The third-saving bound of 126 gives an independent route to that two-saving result. The rank-five all-point certificate already credits every forced membership at its baseline price. [Original pair price](radius-core.md#residue-three) · [Two savings](two-savings.md#theorem) · [Three savings](Multiple-Loss.md#theorem) · [Rank-five pair price](five.md#single-demand-certificates)

## Original and retained orders

Work with an improvement of least loss, then least order and least mass, as in the one-saving proof. Fill every class to maximality. A class contained in a star could be stripped, so none occurs. Orders through eleven already have the required loss bound. Consider weight $W=1$ or $2$. [Normalization](distance.md#lower-bound)

Use Hilton–Milner and `separated(n,w,z)` only with $z$ the positive support size, so it counts independent sets on ordinary points. With $W=1$ this leaves $n\le20$. With $W=2$ it leaves $n\le19$, and at nineteen the support must have size two. The unmarked Hilton–Milner deficiency is increasing with positive forward differences at 37, and every positive weight adds deficiency, so the finite order check stops at 36. [Original size bounds](distance.md#lower-bound) · [Exact replay](marked_radius_audit.py)

No ordinary point centers two Hilton–Milner classes. Dropping
its point and two classes would give a two-saving palette with loss
at most 28, contradicting 70. All losses avoid an ordinary center
by the [one-exception comparison](center-loss.md#a-forced-loss-at-each-neighbor).
The same center comparison gives $h_x\le e_x$ at a marked point because $4e_x>W$. A double mark centers at most one such class by the neighbor comparison for two exceptions. The exceptions at marked centers survive removal of ordinary centers, since each ordinary point in such an exception lies on an original deficient neighbor of it. [Center comparison](center-loss.md#a-forced-loss-at-each-neighbor) · [Extra color](center-loss.md#one-extra-color) · [Double center](pair-layers.md#center-counts) · [Intact exceptions](three-loss.md#what-survives-deletion)

The two-saving bound gives the three-deletion rule. Draw an edge from an ordinary Hilton–Milner center to each other ordinary center in its exception. Four centers with no edge among them form a site missed by their four classes. Those classes can repair at most four memberships off the site, so the two-saving bound forces a deficit there, contrary to absence of loss at ordinary centers. Thus any collection of deleted centers has at most three sinks, which are precisely the exceptions surviving deletion. The resulting loss is at most 29. This argument works through order 20. In particular the deletion cannot reach nine points, where the marked loss is at least 30. [Ordinary center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers) · [Nine points](marked-nine.md#theorem)

At order nineteen with two unit marks, an independent profile check forces at least twelve Hilton–Milner classes. At most two have marked centers, so there are at least ten distinct ordinary centers. Removing ten would reach nine points, a contradiction. Therefore $n\le18$ for two units. To see the profile check, let $C$ be the sum of the class size caps from their original types, $R$ the sum of their unforced caps, and $F$ the sum of memberships forced by their ordinary pairs on ordinary sites. If $D_M$ is the total demand on sites meeting the marks, then the number $I$ of independent ordinary sites obeys
$$
 I\le 26+\min(R,C-F-D_M).
$$
Indeed independent ordinary sites require unforced memberships, while the ordinary forced memberships contribute to neither these sites nor the marked demand. Use also the unweighted independence bound on the entire graph, which must leave at most $26+R$ independent sites. For fewer than twelve Hilton–Milner classes, the whole-graph test and size bound leave 419 type profiles. Vary the number of ordinary pairs of a $t$-star over $\{0\}\cup[\max(0,t-2),t]$ and for a triangle over $\{0,1,3\}$. The ordinary graph lower bound rejects all 6,640,590 comparisons with a nonnegative upper bound. [Original-pair size caps](retained-pairs.md#theorem) · [Independence bounds](pair-layers.md#how-far-can-the-pairs-cover) · [Exact replay](marked_radius_audit.py)

## Retained profiles with at most 29 losses

After all ordinary Hilton–Milner deletions, the number of classes on the $m$ retained points is $m-7+W$. For each class use only its original pairs contained in those points. The retained bounds give both the size cap for that number of pairs and the forced members. Write $C$ for the sum of the size caps and $V$ for total demand. Then total waste is at most $29+C-V$. On ordinary sites the forced families waste at least $(F+I-\binom{m-z}4)_+$, where $F$ counts their forced memberships and $I$ counts independent ordinary sites. On marked layers use the excesses computed separately by the marked subsets. For a unit mark the disjoint-neighbor bound supplies a second estimate on its one-mark layer. These layer bounds charge disjoint sites. The uniqueness test for the ordinary center of a three-leaf star holds at original orders through 20, since two such classes have at most $2(20-4)=32<44$ exceptions together. The retained profile test needs no cap on the number of three-leaf roles at a marked center. [Retained size caps](retained-pairs.md#theorem) · [Marked-layer charges](pair-layers.md#how-far-can-the-pairs-cover)

With one mark the test leaves two and 63 profiles on fifteen points for zero and one marked Hilton–Milner center, respectively. It leaves none on sixteen through twenty. Their 24 ordinary graphs on fourteen points all fail, in 2,966,522 prefixes. At retained order fourteen the additional crossing-degree bound applies with distinct pairs. Ordinary pairs cannot repeat, since the two corresponding colors and the pair can be deleted together. A pair through the mark cannot repeat by mark erasure. The crossing-degree estimate works with 29 losses and the relaxed marked-role bound. Its remaining 23 ordinary graphs are the existing thirteen-point tests, all rejected in 110,204 prefixes. Thus the retained order is at most thirteen. [Crossing-degree estimate](crossing-degree.md#extra-forced-memberships) · [Mark erasure](layers.md#erasing-a-mark-without-increasing-any-loss)

With two units the test leaves no profile on thirteen points without a marked Hilton–Milner color. On fourteen points its 119 profiles all have two marked Hilton–Milner colors. Their 15 ordinary graphs on twelve points all fail, in 3,226 prefixes. It leaves no profile on fifteen through eighteen. Thus the retained order is at most thirteen, and at thirteen at least one marked Hilton–Milner color is necessary. [Profile and graph checks](marked_radius_audit.py)

## Using the lower-order checks

For one unit, a retained order of ten is excluded by returning one ordinary center. Its external-exception comparison allows 32 losses on the eleven-point ground. Restoring a center and removing only the other centers increases loss by at most three, so the comparison applies regardless of the original number of centers. If every exception was internal, there were at most three deleted centers and the internal-exception comparison uses its original allowance of 28. The marked checks at retained order eleven use only the 29-loss bound and regular completions on eleven. For retained orders twelve and thirteen use the same 29-loss targets for the regular colors and the marked Hilton–Milner color, when present. These comparisons finish the one-unit branch. [Return at ten](return-ten.md#what-one-center-pays) · [Return at eleven](return-eleven.md#one-marked-point) · [Final targets](retained-catalog.md#how-far-the-large-lists-have-to-reach)

For two units, retained orders ten through thirteen have allowance $42-m\ge29$ in the original two-unit tests. Their three-leaf center caps apply to all original orders through eighteen. At a unit mark, three such roles have at most $3(18-4)=42<44$ exceptions, and the ordinary limit follows from the preceding comparison. Thus none of these retained orders can survive. The nine-point return cases of the old two-unit argument are already excluded by the bound of 29. [Two-unit exact tests](two-loss.md#all-retained-transversal-pairs)

## Replay

From this directory with Python assertions enabled, run
`leancap-run bash replay-marked-radius.sh`. The output of the
C++ checker lists the number of queries in orders twelve, thirteen
and fourteen, in that order. The individual steps are as follows.

```sh
g++ -O3 -std=c++17 -march=native marked_radius_graphs.cpp -o /tmp/marked-radius-graphs
for weight in 1 2
do
  leancap-run python3 -B marked_radius_audit.py "$weight" "/tmp/marked-radius-$weight.txt"
  leancap-run /tmp/marked-radius-graphs "/tmp/marked-radius-$weight.txt"
done
```
