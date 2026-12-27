# The cost of sharing a triple

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**Three arbitrary intersecting families on ten points miss at least 27 four-sets.** This is sharp. At nine points two families miss at least 30, also sharply. The later proofs give [30 at nine](marked-nine.md#theorem) and [27 at ten](marked-ten.md#theorem) for arbitrary marks. The [full result](distance.md#theorem) gives 27 at every order from ten onwards and every weighting.

Run `bash replay27.sh` in this directory for the computer-assisted nine- and ten-point proofs. This uses Python 3.10 or later and GNU C++17 with assertions. The script checks the finite statements. The reductions and external extremal results are mathematical inputs.

### Proof guide

1. [One majority and the two equality geometries](#one-majority-two-unrestricted-families-and-a-second-equality-pattern) gives the dominant-triple argument. [Nine points](#nine-points-without-any-class-restriction) adds paths of incompatible color requirements. [Three color mergers](#no-marked-improvement-at-nine-points) treats point marks.
2. [Seven exceptions to a majority](#seven-exceptions-to-a-majority-with-the-other-two-classes-arbitrary), [four special points](#why-three-layers-do-not-suffice) and [two transversal pairs](#two-transversal-pairs-and-the-simultaneous-trace-test) constrain one class while leaving the other two unrestricted.
3. [Testing 21 whole complements](#direct-proof-by-testing-whole-complements) gives a short independent proof. [The single-pair argument and capacity bound](#one-transversal-pair-and-the-unrestricted-ten-point-theorem) finish ten points. [Higher orders](#what-remains-at-higher-orders) gives the residual problem.

The earlier arguments below apply at all orders under additional hypotheses.

* [Eight exceptions](#eight-exceptions-and-a-second-count-of-profit) permits a mixture of triple majorities and classes of diversity at most eight.
* [Common triples](#three-mutually-intersecting-transversal-pairs-suffice-with-no-diversity-cap) permits arbitrarily many exceptions sharing a triple in each centered class, mixed with majorities.

These hypotheses cannot simply be mixed across theorems. In particular, after maximal enlargement a strict unmarked improvement needs both a nonmajority class of diversity at least nine and a class with at most two transversal pairs. They could be different classes. The [marked search](#search-for-a-strict-improvement) is exploratory. The later unrestricted proof uses [a different reduction](distance.md#lower-bound).

## Six exceptions

For $n\ge8$, take $n-7$ intersecting families of four-sets. Suppose each is contained in a triple majority or has a center outside at most six of its members. Then at least **27** sets are missed. The three disjoint majorities and added stars attain this for every $n\ge10$. This doubles the diversity allowance in [the earlier theorem](triangle-radius.md). No marks are allowed.

Restrict away star classes and their centers as before. Both alternatives persist (a majority losing a point becomes star-contained). Complementary pairs give 35 at eight. A strict improvement with no stars has $n\le18$ by the [nonstar profile bound](radius-core.md#residue-three) and [order 19 exclusion](endpoints.md). These bounds apply to the actual nonstars. Their maximal enlargements used in the bounds need not preserve the diversity restriction.

Designate $j$ majorities and $H=n-7-j\le11-j$ centers with repetitions. Outside the centers are $m\ge7+j$ core points. Call a core set independent if it takes at most one point of each designated triple.

## When a matching fails

First take $m=7$. There are no majorities and all centers are distinct. Count the 35 core sets and also all sets with exactly one center. For class $i$ let $a_i,b_i$ count its exceptions of these two kinds respectively, and let $f_i$ count sets through its own center and three core points absent from this class. The misses in this collection number at least
$$35-\sum_i(a_i+b_i-f_i).$$
A core exception forbids the complementary triple at its center, so $f_i\ge a_i$. Call a class profitable if its summand is positive. It has $b_i>0$ and $f_i\le5$.

An exception with another center and core triple $T$ forbids all four triples disjoint from $T$. Two distinct triples give at least seven prohibitions since their neighborhoods intersect in at most one triple. Thus there is only one such $T$ per profitable class. Among its core exceptions at most $f_i-4$ can fail to contain $T$, by taking complements. Hence at least
$$a_i+b_i-(f_i-4)\ge5$$
distinct exceptions contain $T$. Every member of this class meets $T$, since four points cannot hit five different fourth points. Its profit is at most two.

Now count sets with **two** centers. For every two profitable classes whose triples intersect, at least two core points lie outside their union. Adjoin two such points to the two centers. Neither class can take this set. Distinct pairs give distinct sets, and any coverage must use an exception omitted from the first count. A class with any such exception has $f_i\ge\binom53=10$, since that exception uses at most two core points. Even after charging all six exceptions it contributes no positive profit.

Among $g$ profitable classes the disjointness graph of their triples is triangle-free on a seven-point ground. Mantel's bound therefore gives at least
$$35-2g+\binom g2-\lfloor g^2/4\rfloor\ge27$$
misses in the enlarged collection. This is the reason to keep the second layer of centers.

## The remaining cores

Call a center good if it occurs once and lies in no designated triangle. With $s$ missing triangle vertices counted with multiplicity across the traces, at most
$$B=\min(11-j,2(m-7-j)+s)$$
classes with centers are bad. Indeed each repeated center of multiplicity $r$ costs at most $2(r-1)$ classes.

Run `python3 six.py`. For each core with $m\ge8$ the checker establishes one of two certificates.

1. There are at least $27+6(11-j)$ independent four-sets. Only exceptions can cover these.
2. After repeatedly removing independent triples with fewer than six disjoint remaining partners, there is a matching of $27+6B$ independent four-sets to remaining triples by disjointness.

In the second case count the matched four-sets together with every remaining triple extended by any good center. All avoid every majority. In each good class first replace its counted core exceptions by their matched triples, then greedily replace its other counted exceptions by disjoint remaining triples, without repetition inside this class. Six choices suffice. Adjoining its center produces distinct counted sets forbidden in this class and available only to exceptions elsewhere. Thus every counted good exception adds one distinct obligation beyond the initial matched sets. Bad classes can pay at most $6B$ obligations, as their regular members lie outside the collection. This leaves 27 misses.

For completeness the enumeration adds each triangle trace by selecting old vertices and appending fresh ones, allowing sizes zero through three. Sorted incidence masks modulo permutation of the triangle indices preserve every needed datum. Pad with isolated points. Each missing vertex reduces the edge budget by at least one, so the [affine price test](triangle-radius.md) at $3j-s$ edges can certify the first alternative even partway through generation, using only losses already incurred. The surviving trace counts in increasing $(m,j)$ order are 1, 4, 2, 15, 7, 81, 16, 399, 1822. The checker uses the earlier price and independence routines. It does not reprove the order reduction.


## Seven exceptions

**The same sharp bound holds with seven in place of six.** Use the same order reduction. Run `python3 seven.py` for the matching proof with threshold seven and the same bad-center allowance multiplied by seven instead of six. The finite test omits the following two cores, handled below. At $(m,j)=(13,6)$ fill out all partial traces to triples. The program generates every five-triple prefix modulo relabeling without price pruning, then tries all 286 last triples via bit masks of covered four-sets. The minimum independent count is 87, exceeding $27+7(11-6)$.

### Seven points

Repeat the first argument. Positive profit implies $f_i\le6$, so two distinct external triples are still impossible. Five extensions still force every member to meet the one triple. Profit is now at most three. Two-center exceptions still force ten absences.

Write $d_x$ for the multiplicities of the seven points among the $g$ profitable triples. A pair with intersection size $r$ forces $\binom{1+r}2\ge r$ two-center holes. Thus the total misses are at least
$$35-3g+\sum_x\binom{d_x}2\ \ge\ 35-3g+((3g)^2/7-3g)/2.$$
The quadratic has minimum $35-63/8>27$. This counts multiple holes from a single pair of centers, which the earlier triangle-free estimate discarded.

### Eight points and one full majority

All centers are distinct and outside the majority triple $M$. Write $F$ for the five other core points. Count only the 30 core sets of type $1M+3F$ and sets through one center with triple of type $1M+2F$. Define $a_i,b_i,f_i$ using just these sets. A counted core exception forbids both triples with the complementary free pair and either different majority point. Each forbidden triple occurs for at most two core exceptions, hence $f_i\ge a_i$.

A profitable class needs a counted exception with another center and triple $T$ of type $1M+2F$. Its six forbidden triples are exactly the product of the other two majority points and the three pairs on the remaining three free points. Distinct $T$ give distinct products. Since $f_i\le6$, these are all the prohibitions. Every counted core exception must contain $T$, since both of its prohibitions belong to that product. Thus all seven exceptions counted for positive profit contain $T$, and profit is one. Again every member meets $T$.

Any pair of profitable centers forces a hole through those centers. Outside their two triples there is a free point and at least one further core point. Take these two points. This avoids the majority and both classes. An exception containing at least two centers forbids at least nine counted triples (deleting two free points leaves nine, deleting one of each leaves twelve and deleting two majority points leaves ten). Such a class cannot profit even charging every exception. The total is at least $30-g+\binom g2\ge29$.


## Eight exceptions and a second count of profit

**The theorem holds with eight exceptions.** The point count by itself now falls short. We use the fact that every saved core set must put its complement somewhere else.

### Seven core points

Write $L_i$ for the distinct triples occurring in exceptions of class $i$ with exactly one other center, and $L$ for their union. Call them labels. Independently of diversity, the number of misses on the first two layers is at least
$$35-|L|.$$
Indeed for each triple $S$ outside $L$, either its core complement is missed or a class taking that complement cannot take its own center with $S$. No other class can take the latter without using label $S$. These witnesses are distinct. A strict improvement requires at least nine labels.

Let $c_i$ count exceptions with at least two centers and put $p_i=a_i+b_i+c_i-f_i$. If we exhibit $P$ distinct two-center sets absent from both their centered classes, then misses number at least
$$35+P-\sum_i p_i.$$
The exceptions counted by $c_i$ have already been allowed to cover those sets. Any $c_i>0$ forces $f_i\ge10$, hence $p_i\le-2$.

Call the $g$ classes with $p_i>0$ profitable. Each has a label, $4\le f_i\le7$, and $p_i\le4$. We first show that it has a triple $T_i$ such that **every member with its own center, one further center and two core points meets $T_i$**.

With one label the five-extension proof above works unchanged. Two labels force at least seven forbidden triples. Three force at least nine by inclusion-exclusion, since distinct four-element neighborhoods overlap in at most one triple. With two labels we must have $f_i=7$ and eight exceptions. Every core exception contains at least one label, by complementing the seven prohibitions. Hence one label has at least four distinct extensions. A set of the specified type avoiding that label can hit at most three extension points because its own center is unavailable. This proves the claim.

For profitable pairs count all two-center sets with core pair outside both triples. Their number is
$$P_0=\sum_{i<j}\binom{1+|T_i\cap T_j|}2\ \ge\ Q(g),$$
where $Q(g)$ is the sum of seven binomial coefficients $\binom d2$ for the balanced distribution of $3g$ incidences. A strict improvement requires
$$\sum_{p_i>0}(4-p_i)+\sum_{p_i\le0}(-p_i)+(P-P_0)
\le 4g-9-P_0.$$
For $0\le g\le11$ the only nonnegative upper bounds $4g-9-Q(g)$ are respectively $1,2,2,0$ at $g=3,4,5,6$. In particular two labels in a profitable class are now impossible since profit one costs three units. Its only label is $T_i$.

Consider a label $S$ outside the profitable list. It intersects at least two profitable triples. Otherwise $g-1$ of them lie in the four-point complement of $S$. For $g\ge4$ their pairs alone cost at least $3\binom{g-1}2>4g-9$. For $g=3$ the pair costs at least three, exhausting the allowance. These two triples must then have union of size four and the third must be disjoint from both, making it $S$ itself.

An occurrence of $S$ in class $i$ includes one other center. Pick a profitable class $j$ meeting $S$ in its label and different from that other center. The two centers $i,j$ with a core pair outside $S\cup T_j$ give another prohibition, by disjointness from the occurrence and the defining property of $T_j$. Count one such set per outside class supplying any new label. All are distinct and additional to $P_0$.

Thus at most two classes supply new labels. Each such class has $p_i\ge-1$ after paying for its prohibition, so $f_i\le9$. Four labels would force at least $16-6=10$ prohibitions. If two classes supply new labels both must have $p_i=0$, hence at most two labels each. For $g=3,6$ this already contradicts nine labels. For $g=4,5$ the only remaining numerical possibility is five profitable classes and two suppliers with two labels each. Both units are spent, so every $c_i=0$. Consequently all $P_0\ge9$ two-center prohibitions are actual misses in addition to the $35-|L|$ first-layer bound. This finishes the contradiction.

### Other cores

For the full majority on eight core points use the same 30-set count. Two different six-element products overlap in at most three elements (different majority points) or two (different free pairs). Thus $f_i\le7$ permits only one label. Of the $a_i$ core exceptions, those missing this label each use at least one prohibition outside the product. If $f_i=7$ there is only one outside prohibition, used by at most two core exceptions. Hence at least six extensions of the label remain in this case, and at least seven when $f_i=6$. Each profitable class forces the same pair holes as before. Two-center exceptions still cost at least nine prohibitions. The result is $30-2g+\binom g2\ge27$.

For a trace consisting of a pair on eight core points there is one bad center and at most nine good ones. The checker matches 44 core sets with minimum remaining triple degree seven. Use the earlier greedy replacement in good classes, dropping at most one counted exception per good class to meet the degree guarantee. This leaves $44-8-9=27$. Run `python3 eight.py` for this and all remaining finite checks. The 13-point minimum 87 still suffices.


## Three mutually intersecting transversal pairs suffice, with no diversity cap

**Theorem.** For unmarked four-sets the sharp lower bound 27 holds if each class admits three distinct, pairwise intersecting transversal pairs. A transversal pair meets every member. The three pairs either form a triangle, giving a subfamily of a triple majority, or share a center, in which case every exception contains the three leaves. The latter condition allows an arbitrary subfamily of extensions of that triple. The number of exceptions may grow with the order.

In particular any unmarked improvement, enlarged to maximal intersecting families, needs a class with at most two transversal pairs. Indeed maximality forces every extension of a transversal pair, and disjoint pairs would have disjoint extensions. We do not require that arbitrary enlargement preserve a chosen triple of pairs.

Strip star-contained families and their centers. A restricted majority losing one of its points becomes star-contained. A centered family losing a leaf loses all its exceptions. Stop at eight points with the usual 35 bound. Write $n$ for the remaining order. The checker for this section is `python3 common.py`.

### High orders and single exceptions

A centered family with one exception has four forced pair stars available for the count: draw the center joined to all four points of the exception. Only the exception avoids all drawn edges. For two or more exceptions draw just the three pairs to the common triple. At most $n-4$ members avoid these edges. Indeed a regular member avoiding the leaves must hit each distinct fourth point of an exception. For two exceptions there are at most $n-6$ such regular members, for three at most one, and for more none. Draw the triangle for a majority.

With $r$ single-exception classes we thus have at most $3(n-7)+r$ edges. A strict improvement implies at most $26+(n-4)(n-7-r)+r$ independent four-sets. The affine price test rules this out at orders 19 through 36. From 37 on the Hilton–Milner capacity bound suffices, checked by forward differences. At orders 15 through 18 the same price test forces at least $2,5,8,11$ single-exception classes respectively. Designate exactly that many as special, writing $r$ henceforth for this designated number, zero below 15. Extra single-exception classes can use the ordinary common-triple rule.

### Seven core points

Retain the previous notation for centers and core. Here all centers are distinct and there are no majorities. Each ordinary class gets one fixed exception triple. Let $u$ count ordinary classes whose triple lies in the core. These can supply at most $u$ distinct labels. All other classes with a one-center exception are called suppliers. A special supplier has just one such exception. An ordinary supplier has its fixed triple through another center, so has no core exception and its $b$ labels contain the same core pair. Thus $1\le b\le5$. These suppliers have no core exceptions in either case.

For $b=1,2,3,4,5$ the supplier forbids at least $f=4,7,9,10,10$ triples at its own center. Count triples on the five points outside the common pair missing at least one of the $b$ chosen points. At most $u$ prohibitions per supplier can be paid by the ordinary core labels. The remaining supplier exceptions can save at most one miss each. Precisely, start with the complementary witnesses for the $35-u$ triples outside the ordinary core labels as in the eight-exception proof, temporarily ignoring supplier exceptions. None of the singleton witnesses uses a supplier center since no supplier takes a core exception. Thus we can add the supplier prohibitions separately and obtain at least
$$35-u-\sum_{\rm suppliers}\bigl(b-\max(0,f-u)\bigr)$$
misses.

Here $u\le6$ except when all seven classes are ordinary core classes, already settled by the label bound. Each summand is at most one, and is nonpositive for $u\le3$. Thus up to eight centers the bound suffices. With ten or eleven centers the special count gives $u\le2$. With nine centers only $u=4$ and five special suppliers could fail. In that case all four ordinary labels must fill prohibitions at each supplier or we recover the missing unit. Hence all five supplier labels have the same four disjoint triples, so are identical by taking the complement of their union. There are at most five labels in total, a contradiction.

### One full majority on eight core points

Use the earlier 30 core sets and 30 triples of types $1M+3F$ and $1M+2F$. All centers are good. First suppose $n\le15$. Count only the singleton sets through the $q=n-8-r$ ordinary centers. There are at most six such centers. Allow each special class one exception for the entire calculation, including the two-center sets used below.

For each ordinary class count its core and counted singleton exceptions, minus its forbidden counted triples. A positive profit needs a singleton exception, since core exceptions alone force at least as many prohibitions by the two-to-two incidence count. Its triple $T$ forces six prohibitions. If the fixed exception triple contains another center, there are no core exceptions and at most four counted singleton exceptions (extend a fixed pair to type $1M+2F$). Thus in a profitable class the fixed triple is $T$ itself. There are at most three core extensions and $q-1$ singleton extensions. Profit is at most $q-4$, and at least seven extensions force all members to meet $T$.

Each profitable pair forces a two-center hole as before. An ordinary class with a counted two-center exception has at least nine prohibitions. If its fixed triple contains one center it can take at most four counted singleton exceptions and at most $q-2$ counted two-center exceptions. With two centers in the fixed triple it can take at most seven two-center exceptions and no singleton or core exception. Thus these classes cannot profit even counting the extra layer. The bound is
$$30-r-(q-4)g+\binom g2\ge27$$
for $r=0,q\le6$ or $r=2,q=5$.

At orders 16 through 18 there are at most three ordinary centers. Restore all singleton sets. Let $L$ consist of the labels supplied by ordinary classes with a core exception triple and at least one counted singleton exception. Write $\ell=|L|\le3$. Ignore all singleton prohibitions with labels in $L$, and correspondingly give no credit for covering those singleton sets. Each source class of $L$ takes at most three counted core sets and still has at least $6-\ell$ prohibitions.

Other classes with counted singleton exceptions have no core exceptions. With just one singleton exception they still have at least $6-\ell$ prohibitions. With two or more they use distinct triples since their fixed triple contains a particular other center. Two different products of prohibitions have union of size at least nine. Thus at most four singleton exceptions cost at least $9-\ell$ prohibitions. Finally the classes with no counted singleton exceptions can collectively gain at most $\ell$: take the distinct core sets they cover. The union of their forbidden triples before deleting $L$ has size at least the number of these sets by the two-to-two count. After deleting $L$ at most $\ell$ is lost. This gives at least 27 misses.

### All remaining traces

Use $j$ majorities and $h=n-7-j$ centered classes. On $m$ core points an ordinary class takes at most $m-3$ core sets, a special class at most one. Apply the affine price at budget $3j$ against the threshold $27+(m-3)(h-r)+r$. Generate surviving partial triangle traces as before, charging each missing vertex one edge. For each remaining trace try every allowed count of bad centers and every split into special and ordinary classes. The checker may choose $d=0,1,2$ separately in each case. Take independent core four-sets $I$ and independent core triples $J$ meeting the union of the traces in at least $d$ points. Count $I$ and all extensions of $J$ by one good center.

Here are the exact bounds in the routine **score**. Bad classes can only contribute exceptions. For an ordinary class whose fixed triple $T$ lies in the core, allow every extension in $I$ and, if $T\in J$, one per good center other than its own. For a triple through one other center, allow all extensions of its core pair into $J$ at that center. More centers give zero. For good classes subtract the number of triples in $J$ disjoint from the core part of the fixed triple whenever every regular counted member must meet that part. This holds if any fourth extension point is another center or if there are at least four extensions, since a counted regular member has just three core points. Otherwise **small** tries every selection of up to three counted exceptions and subtracts the union of their disjoint neighborhoods in $J$; ignoring uncounted exceptions only helps the class. A good special class can gain one only if a possible exception has no disjoint partner in $J$. A bad special class costs at most one.

The checker takes the largest allowed net contribution per class type. The 25 surviving choices of trace and counts after the preliminary tests all leave at least 27 misses. This completes the common-triple theorem.


## One majority, two unrestricted families, and a second equality pattern

On ten points suppose just one of the three families is contained in a triple majority. **At least 27 sets are missed, and the missed sets at equality have exactly two types up to permutation.** This argument uses no diversity or transversal hypothesis on either remaining class.

Fill the majority on $M$ and choose one of the two remaining colors at each covered set outside it. Partition those 140 sets into 35 blocks indexed by triples $T$ of the other seven points $U$. Each block contains the three copies $T+x$ for $x\in M$ and the fourth set $U\setminus T$.

Call a color dominant at $T$ if it occurs on at least two copies. A disjoint triple cannot use this color on even one copy, because one of the two indices differs from its own. Thus the dominant red and blue triples form disjoint intersecting families $A,B$ on seven points. Write $Z$ for the remaining triples, and $N$ for disjointness neighborhood. A block in $Z$ covers at most two sets. If both colors appear on copies then the fourth set can take neither, and otherwise at most one copy is colored. A block in $Z$ with neighbors of both dominant colors cannot color any copy. Hence the losses are at least
$$2|Z|+|Z\cap N(A)\cap N(B)|.$$

Run `python3 dominant.py`. The minimum is 27. Here is the finite argument. The checker enumerates maximal cliques in the intersection graph of the 35 triples by pivoting. A maximal extension must use the pivot or a nonneighbor of it, and previously visited branches are retained as exclusions. There are 6127 maximal families and 15 orbits under all permutations of seven points. Enlarge $A,B$ independently, permitting overlap, and fix the first enlargement up to permutation. It suffices to try unions of size at least 22, since fourteen nondominant blocks already cost 28. Allocate each overlap element to either side and then delete every possible subset retaining union size at least 22. This includes every original disjoint pair.

At equality both families have size 13, all nine remaining triples have neighbors of both colors, and the checker verifies the following alternatives. In each case the two supports are disjoint.

* Both families consist of triples taking at least two points of a fixed triple.
* One is a majority on $Q$. The other consists of a triple $P$ and all triples through the remaining point $s$ meeting $P$.

These descriptions also give constructions. Color all three copies of each dominant triple accordingly. Give its complementary four-set the opposite color. For nondominant triples color the complementary four-set arbitrarily. Four-sets on seven points meet one another, and each meets every copy except those in its own block. Dominant families are intersecting, so the assignments work. Equality forces every dominant block full and only the three copies missed in every other block. Enlarging the initial majority could not have added any coverage at equality.

The first pattern misses the usual sets through a spare point and one from each of three triples. The second misses precisely the sets with one point of $M$, **two of $P$**, and one of $Q$. There are again $3^3=27$. No point belongs to every miss in this second pattern. In particular a proof that assumes a common spare point at equality would exclude a genuine optimizer. Adding full stars extends both examples to higher orders.

## Search for a strict improvement

Compile [seek27.cpp](seek27.cpp) with `g++ -O3 -std=c++17 seek27.cpp -o seek27` and keep assertions enabled. The following are heuristic runs. Each insertion removes conflicting memberships of the chosen color, then tries to refill newly short sets from the other colors. A temperature schedule permits temporary losses. The search imposes no condition on transversal pairs, centers or diversity. The best state of each run is rechecked by direct disjointness tests and a fresh positive-part sum.

| Invocation | Initial state and scope | Runs | Best loss observed |
|---|---|---:|---:|
| `./seek27` | Empty, orders 9–14 with zero, one or two distinct unit marks | 144 | 30 |
| `./seek27 all` | Empty, every integer partition of every mass through the [order bounds](radius-core.md#residue-three) | 88 | 30 |
| `./seek27 all warm` | Same profiles, disjoint majorities plus stars | 88 | 27 |

The last run starts at 27 for orders at least ten and 33 at nine. No run found a strict improvement. In particular even the best empty-start runs missed the known optimum of the restricted problem. These experiments give no lower bound.


## Nine points without any class restriction

**Theorem.** Two arbitrary intersecting families of four-sets on nine points miss at least **30**, sharply. Take disjoint groups of sizes three and five and a spare point. Their strict majorities miss exactly the sets with one from the first group, two from the second and the spare, giving $3\binom52=30$.

The two equality patterns on ten points suggested retaining the seven points that remain after removing the majority triple. Here we remove only two points. The third copy disappears. The sets through both removed points now play a decisive role in carrying incompatibility between blocks.

Take a partial red-blue coloring with exactly 29 misses, discarding extra memberships and coverage if necessary. For a pair $M$ write $U$ for its seven-point complement. Form 35 blocks consisting of the two copies $T+x$ for $x\in M$ and the complement $C_T=U\setminus T$, one block per triple $T$ of $U$. There are also 21 sets $P_e=M\cup e$ indexed by pairs $e$ of $U$.

### Choosing the pair

Some choice has at least twelve completely covered blocks. Indeed each miss spoils at most one block per choice of $M$, and none when it contains $M$, so its total charge is 30. Two missed copies in one block save at least one charge, even when the complement is also missed. Each pair of misses intersecting in three points contributes just such a saving at the pair formed by their symmetric difference. There are at least $4\cdot29-\binom93=32$ such pairs by counting triples in the misses. Thus the sum of full block counts is at least $36\cdot35-30\cdot29+32=422>36\cdot11$.

### Loss beyond the block count

Fix this pair. Let $A,B$ be the triples with both copies red, respectively both blue. These are disjoint intersecting families. Every full block is dominant because its complement touches both copies by disjointness. Write $a=N(A), b=N(B)$ for disjointness neighborhoods on triples. A copy over $a$ cannot be red and a copy over $b$ cannot be blue. For $m=|A|+|B|\ge12$ the baseline loss is
$$35-m+|a\cap b|.$$
Indeed every nondominant block loses at least one and over $a\cap b$ both copies are absent.

Equality with the baseline in a block requires a **red** complement on $R=B\cup(a\setminus b)$ and a **blue** one on $S=A\cup(b\setminus a)$. For example, in $a\setminus b$ either both copies are blue or at most one is blue and no copy is red. In the latter case one blue copy and the red complement are necessary to lose only one. On $a\cap b$ the complement must be present but its color is free. These three sets of indices are disjoint.

Join each required or flexible complement to the three pair vertices indexed by its subpairs. These are disjointness edges since $P_e$ misses $C_T$ exactly when $e\subset T$. Every path from a red requirement to a blue requirement through pair vertices and flexible complements costs one additional loss. Otherwise the endpoints have opposite colors along an even, fully colored path. A failed endpoint requirement costs an additional loss in that block even if the complement has the wrong color rather than being absent. Internally disjoint paths with distinct endpoints charge disjoint losses.

### Finite certificate

Run from this directory with assertions enabled.

```bash
set -eo pipefail
g++ -O3 -std=c++17 -Wall -Wextra nine_flow.cpp -o /tmp/stahl-nine-flow
python3 nine_orbits.py | /tmp/stahl-nine-flow
```

Exchange colors so $|A|\ge|B|$. The [orbit generator](nine_orbits.py) uses the maximal-family enumeration from [the ten-point check](dominant.py), takes every subfamily of size at least six of one maximal representative per orbit, then quotients again by all 5040 permutations. This gives 530 representatives. The [flow checker](nine_flow.cpp) tries every intersecting $B$ outside $A$ with $12-|A|\le |B|\le|A|$. After taking a triple it excludes all disjoint triples from later choices. No maximality is required of either actual family.

Of 74,906,915 pairs, only 2,737 survive the baseline and greedy disjoint paths of length two. For each survivor the checker restarts with the full graph, splits each internal vertex into input and output with capacity one and gives each endpoint unit capacity at the source or sink. It augments along residual paths until the baseline plus flow reaches 30. All cases reach that threshold. Integral flow decomposes into the required disjoint paths after cycles are removed. This excludes 29 misses. The argument here concerns unmarked order nine.


## Seven exceptions to a majority with the other two classes arbitrary

**Theorem.** On ten points a strict unmarked improvement must have at least eight members outside **every** triple majority in **each** class.

Assume green has at most seven members outside the majority on $M$. Choose one color per covered set and suppose at most 26 misses. Keep the ten-point blocks on $U$ and form $A,B$ using red and blue after ignoring green. Use $Z,a,b$ for the nondominant triples and the two disjointness neighborhoods as before. The red-blue baseline on the blocks satisfies
$$27\le L=2|Z|+|a\cap b|\le33.$$
The upper bound counts all seven possible green repairs. There is one additional baseline unit on each triple of $a\cap b$ because all copies there lack red and blue.

### A separate count for each of the three indices

For $x\in M$ let $D_x$ consist of dominant triples whose copy at $x$ lacks the dominant color. These sets are pairwise disjoint, and each entry costs at least one red-blue loss in its block. Even a copy switched to the opposite color costs one, since the complement must then lack both colors. Let $G_x$ consist of the triples in $Z$ whose copy at $x$ is green.

For $D\subseteq A\cup B$ let $E(D)$ contain the pairs $e$ on $U$ avoided by some triple of $A\setminus D$ and by some triple of $B\setminus D$. For $G\subseteq Z$ put
$$K(D,G)=\{e\in E(D): e\text{ is disjoint from some }T\in G\}.$$
For every $e\in K(D_x,G_x)$ the set $(M\setminus\{x\})\cup e$ is missed. The three differently colored witnesses to its exclusion all use the **same** index $x$. These sets for different indices are distinct and lie outside the blocks.

Write $k_x=|K(D_x,G_x)|$. Two necessary inequalities are
$$\sum_x (|D_x|+k_x)\le33-L,\qquad
\sum_x (|G_x|-k_x)+|Z\setminus(a\cup b)|\ge L-26.$$
For the first, erase green on the blocks, adding at most seven losses. For the second, count actual misses. The gain over baseline on a nondominant triple is at most its green copy count, except for a possible extra unit when the complement is green. A green complement excludes green copies. If one neighborhood hits the triple, only one copy can then be colored, by nondominance. If both hit, none can be colored. Thus the extra unit is possible only outside both neighborhoods. Dominant blocks cannot improve on their zero baseline.

### Exact test and final two obstructions

Compile [ten.cpp](ten.cpp) with assertions and feed it the same representatives as before.

```bash
set -eo pipefail
g++ -O3 -std=c++17 -Wall -Wextra ten.cpp -o /tmp/stahl-ten
python3 nine_orbits.py | /tmp/stahl-ten
```

Since $|Z|\le16$, the larger dominant family has size at least ten. The checker enumerates disjoint pairs as before, now with union size at least 19, retaining 50,228 pairs with $L\le33$. For each it enumerates each possible single-index $D$ of size at most $33-L$ and every $G\subseteq Z$. At each cost $|D|+|K|$ retain the maximum positive gain $|G|-|K|$, or zero as a relaxation. Add three such bounds within budget. The code deliberately allows the same choice three times at this stage.

Nine pairs survive, all with $Z\subseteq a\cup b$.

* Four have $L=29$. Every index must gain one. The checker intersects all positive-gain choices of $G$ and finds a common triple outside $a\cap b$. Its three copies would all be green, but this block has baseline only two. The gain bound therefore overcounts by at least one.
* Five have $L=27$, so the earlier equality classification applies to the dominant pair. Every positive-gain index gains just one and spends the full cost six. Thus the other two indices have no deviations or forced misses. The second inequality has no slack. In particular no dominant block can have an actual miss, and there can be no additional misses among the majority sets.

For the latter case fix the positive index $x$, writing $D,G,K$ for its data. For each tested positive choice the checker finds more than $|K|$ triples $T\in D$ satisfying both conditions below.

1. Some pair inside $T$ belongs to $E(\varnothing)$.
2. Some pair disjoint from $T$ belongs to $E(D)\setminus K$.

The deviating copy cannot be green, since condition 2 would give an additional missed majority set at $x$. If the copy takes the opposite color its complement must be green. But condition 1 then gives an additional missed majority set at either other index: the pair lies inside $T$, hence avoids $C_T$, and the other two colors are excluded by the undeviated copies there. Leaving either set uncovered also costs a miss. Even one such triple contradicts equality. This closes the seven-exception test.


## No marked improvement at nine points

**Theorem.** On nine points, for every nonnegative integral point weighting, $2+W$ colors miss at least 27 demanded incidences. Thus a strict improvement anywhere reduces to orders **10 through 18**, after star stripping. The numerical gap between 30 and 27 in the unmarked theorem is useful in its own right here.

Fill and strip any star-contained class, consuming a mark or restricting to eight points as usual. At eight, each complementary pair needs one more name than available. We may induct on mass at nine. For nonstars [Hilton–Milner](https://www.renyi.hu/~pfrankl/FP_Hilton_Milner170818.pdf) bounds each class by $56-4+1=53$. Thus losses are at least $126+56W-53(2+W)=20+3W$. Only masses one and two remain.

### Three mergers for one mark

Let $p$ be the marked point and $V$ the other eight. Keep one color at every covered outer set (a four-set in $V$), with $h$ outer sets empty. Opposite sets in each complementary pair must have different colors if both covered. For each triple $T$ of $V$, let $r_T$ count the distinct colors on outer sets disjoint from $T$. At $T+p$ take up to two of the remaining colors. These choices are independent since the inner sets share $p$. The resulting loss is
$$D=h+\sum_T(r_T-1)_+.$$
Suppose $D\le26$. For colors $i,j$ let $c_{ij}$ count complementary pairs using those two colors and $d_{ij}$ count triples seeing both among the disjoint outer sets.

Merge $i,j$, erasing one endpoint of each conflicting pair. On the resulting two-color outer palette the inner demand is now one. The inner loss before the erasures decreases by exactly $d_{ij}$, and erasures cannot increase it. Thus the unmarked result gives
$$30\le D+c_{ij}-d_{ij}.$$
Every $c_{ij}$ is at least four. Each outer color therefore occurs at least eight times. If $q$ complementary pairs are entirely empty, summing gives
$$3(30-D)\le 35-h+q-\sum d_{ij}\le35+q-D,$$
since $\binom r2\ge(r-1)_+$. Hence $q\ge55-2D\ge3$. The largest color size is at most $35-q\le32$, and the second largest at most 28 since the sizes sum to at most 64 and the smallest is at least eight.

Complement each color's outer sets inside $V$, giving families $F_i$ of sizes $s_i$. Their lower shadows count exactly the $r_T$ incidences. Consequently
$$D\ge h+\sum_i |\partial F_i|-56
=14+\sum_i (|\partial F_i|-s_i).$$
By Kruskal–Katona the excess is at least five for $8\le s\le28$ and at least three through 32. To check the arithmetic, in order from 8 to 32 the minima are

```
8 7 8 8 7 7 6 5 7 8 8 7 8 8 7 7 6 5 6 6 5 5 4 3 3
```

These follow by writing $s=\sum_j\binom{a_j}j$ greedily starting at $j=4$ and replacing $j$ by $j-1$ in each lower index for the shadow. We obtain $D\ge14+5+5+3=27$, a contradiction.

### Two marks and the equality case of capacity

A loss of 26 requires four classes of size 53 with no excess at any set. By the equality case of Hilton–Milner for rank four each has a center and one exceptional four-set, and takes every set through its center meeting that exception. Let $m_i$ count centers at $i$. Since $\sum_i(m_i-e_i)=2$, either one point has surplus at least two or two distinct points have positive surplus.

In the first case select $e_i+2$ classes at that center and complete it to a four-set avoiding all other marks and meeting all selected exceptions. If $e_i\le1$, choose one available point per exception. If $e_i=2$, among four exceptions on eight remaining points two intersect, so three points still suffice. Pad as necessary.

In the second case select $e_i+1,e_j+1$ classes at the two centers. Ignore exceptions already met. Choose two more points avoiding all other marks. For two selected classes one point each suffices. For three, the remaining exceptions if all three are needed have size at least three on six available points, so two intersect. For four, no marks remain to avoid and the remaining four-sets on seven points intersect pairwise, so group them into pairs. In all cases the constructed set gets more than its demand. This contradicts zero excess and finishes the reduction.


## Why three layers do not suffice

**Correction.** On nine points partitioned into a triple $I$ and
a six-set $U$, keep the 105 four-sets meeting $I$ once or twice.
Two stars at different points of $I$ miss just $\binom63=20$
of these sites. There is even a [pair missing only 19](Four-Roles.md#why-the-fourth-point-matters).
If the same color occupies complementary triples at one index
of $I$, the other indices can still use the other color on both
triples. Thus the earlier summation of the single-layer inequality
in [ternary.cpp](ternary.cpp) was invalid.

The [projection onto three colorings](Four-Roles.md#a-projection-when-all-four-positions-are-required)
proves the replacement test by Hilton–Milner alone. It also has
an independent finite replay.

**Application to ten points.** Instead keep a fourth special
point. When green has three transversal pairs through a center,
let $I$ be the three leaves. If fewer than four green members
avoid the center, deleting it gives at least $30-3=27$ misses
by the nine-point theorem. Otherwise there are at least four
distinct extensions of $I$ in green. No extension of a triple
of $U$ by the center can meet all four. Apply
[case 1 of the four-point test](Four-Roles.md#the-two-cases-at-ten-points)
to all four single-point extensions, all four-sets of $U$ and
the extensions of pairs of $U$ by two leaves. It gives 27 misses.

In a maximal intersecting family any two transversal pairs meet,
since all their extensions belong to the family. Three distinct
pairs therefore share a center or form a triangle. In the triangle
case the class lies in the corresponding majority. Together with
the [majority bound](#one-majority-two-unrestricted-families-and-a-second-equality-pattern)
this shows that a strict improvement has at most two pairs in
**every** maximal class, independently of diversity.

## Two transversal pairs and the simultaneous trace test

At ten unmarked points, even **one** maximal class with two distinct transversal pairs excludes an improvement. There is no assumption on the other classes.

Suppose first that the green class has exactly two such pairs, meeting at $x$ with leaves $a,b$. Put $M=\{x,a,b\}$ and $U=[10]\setminus M$. On $U$ let $H$ consist of the pairs $e$ with $\{a,b\}\cup e$ green. Deleting $x$ and using the nine-point theorem gives $|H|\ge4$. No point meets every edge, since it would give a third transversal pair with $x$.

The green sets with just one point of $M$ are exactly $x+T$ for triples $T$ covering $H$. Necessity follows by disjointness and sufficiency by maximality. Write $\mathcal C$ for these triples. We have $|\mathcal C|\ge8$ by the seven-exception theorem. The pairs meeting every member of $\mathcal C$ are exactly $H$, again by maximality: any other green set through $x$ already contains a leaf. The [checker](two_pairs.cpp) enumerates all graphs on seven labeled vertices. Exactly 3150 meet these tests, and each has at most ten covering triples.

### The test in a reusable form

The following weaker hypotheses suffice, without any maximality requirement. Keep every $C_T=U\setminus T$ in the two-color problem. Keep two of the three copies at each $T\in\mathcal C$ and all three elsewhere. For each $e\notin H$ keep **one** set consisting of $e$ and two points of $M$. Choices can vary with the triple or pair. We need only that all retained positions are unavailable to green.

Use the dominant families $A,B$, with dominance still requiring two copies. A nondominant block with $k$ retained copies has baseline $k-1$ misses, plus one if hit by both neighborhoods. The required complement colors are exactly as in the nine-point path argument. Indeed if just one neighborhood hits then at most one copy can be colored, and its color forces the opposite complement. With $L=2|Z|+|N(A)\cap N(B)|$ the baseline is now
$$L-|Z\cap\mathcal C|.$$
A possible improvement requires $L\le36$, hence union size at least 17. Enumerate the larger family up to permutation and the other family as before, trying all labeled profiles. For every pair $e\notin H$ join one unused required red complement and one unused required blue complement containing $e$ in their **indices**, whenever both exist. The retained position at $e$ is disjoint from both complements, so each such path adds a loss. Using the first available indices suffices in all 11,309,269 tests passing the baseline. Compile with assertions enabled and pipe the output of `nine_orbits.py` into the executable built from `two_pairs.cpp`.

For our green class the retained positions are available by construction, taking $\{a,b\}\cup e$ for $e\notin H$. Three or more transversal pairs were covered earlier. Thus at ten points a strict improvement requires **at most one transversal pair in each maximal class**.


## One transversal pair and the unrestricted ten-point theorem

**Theorem.** Three arbitrary intersecting families of four-sets on ten points miss at least 27. Equality is attained by the two patterns above. We do not claim that those patterns exhaust unrestricted equality.

### Direct proof by testing whole complements

Suppose at most 26 sites are missed. Enlarge all three families
to maximal intersecting families. A star would leave at least
[30 misses on nine points](marked-nine.md#zero-or-one-mark-unit)
off its center. Some remaining family has size at least
$\lceil(210-26)/3\rceil=62$, so has a transversal pair by
[Frankl–Wang](#the-capacity-coincidence). Take all such maximal
nonstars by [closing the two links](marked-ten.md#generating-the-large-families).
Only the generation is used here. It makes no assumption about
the ten-point minimum.

On the **whole complement** of each such family join disjoint
sites. Two further intersecting classes can cover all but 26 sites
exactly when deletion of at most 26 vertices leaves a bipartite
graph. Assign a single serving color to each covered site for
one direction and take the two independent parts for the converse.

The function `unmarked_ten` in [marked_small.cpp](marked_small.cpp)
sorts the points by their degrees in the complement and discards
identical relabeled graphs. It then takes one representative from
each connected component of the 42 resulting masks under individual
point swaps. Edges of this auxiliary graph certify actual
isomorphisms. It need not identify all isomorphic copies.

Of the 21 representatives, ten have a point avoided by at most
three members of the chosen family. They give at least $30-3=27$
misses by deletion of that point. The other eleven all fail the
[exact bipartiteness test](eleven.md#finishing-with-two-unrestricted-colors)
at budget 26, in 30,176,089 recursive calls in the recorded run.
The test branches on keeping or deleting a vertex, using disjoint
paths with incompatible endpoint colors for a lower bound. It uses
no assertion about eleven points. This proves the theorem.

Run the executable from [the replay instructions](marked-ten.md#replay)
with argument `unmarked`. The following second proof works with
smaller configurations and gives reusable restrictions on the
colors.

### Double occupancy

Suppose there is a strict improvement and green has a transversal pair $\{a,b\}$. On the other eight points $V$, let $D$ consist of triples $T$ with **both** $a+T,b+T$ green. Write $F$ for all triples meeting every member of $D$. Then $D$ is intersecting and any triple with even one green copy belongs to $F$.

We have $|D|\ge4$. Keep the red-blue coloring of the four-sets of $V$. In an auxiliary two-color problem on nine points add a single new point and color its extension of a triple whenever some color is absent from the disjoint outer sets. These choices do not conflict. If $h$ outer sets are missed and $z$ triples see both colors, then $h+z\ge30$. In the original problem both extensions of each such triple are unavailable to red and blue. Unless it is in $D$, at least one is missed. Hence $26\ge h+z-|D|$.

### If the double triples have a common point

Suppose all contain $x$. On $U=V\setminus\{x\}$ let $H$ be the graph of pairs remaining after deleting $x$ from the doubles. Use $M=\{a,b,x\}$. Outside its majority all green sets are single copies of triples covering $H$, with at most one green copy per triple. Thus there are at least eight covering triples by the seven-exception theorem.

If $H$ has no common point, close it by adding all pairs meeting every covering triple. This leaves the covering triples unchanged. The simultaneous trace test applies: all complements on $U$ are nongreen, the $x$ copy is always nongreen and both other copies survive outside the covering triples. At every pair outside the closure at least one of its extensions by $\{x,a\},\{x,b\}$ is nongreen by the definition of $D$. This gives the contradiction.

If $H$ has common point $y$, the doubles contain $x,y$ and at
least four distinct third points. This is precisely
[case 2 of the four-point test](Four-Roles.md#the-two-cases-at-ten-points).
For $W=V\setminus\{x,y\}$ keep all four-sets of $W$ and all
extensions of triples of $W$ by any of $x,y,a,b$. Each pair $e$
of $W$ also gives a nongreen site $e+x+y$ and one nongreen site
of each form $e+x+i,e+y+j$ with $i,j\in\{a,b\}$, since neither
$e+x$ nor $e+y$ is a double. The test gives 27 misses on these
sites alone.

### The nonstar doubles

For each candidate $x\in V$ put $U=V\setminus\{x\}$. Record the pairs $H$ obtained from doubles through $x$, and the restrictions $C=F|_U,\ J=D|_U$. These restrictions retain triples wholly in $U$. Outside the majority on $M=\{a,b,x\}$ green has at most $|C|+|J|$ members. Choose $x$ minimizing this sum, breaking ties by minimizing $|C|+|D|$. The sum must be at least eight.

[The profile generator](pair_profiles.py) grows intersecting families of triples by adding one triple at a time, sorting points by degree and trying all permutations within ties. A nonstar has at most 16 members by Hilton–Milner. To generate every such family we can skip stars of size at least five: start with one triple and at most three further members excluding its three points, so some ordering becomes nonstar by size four. There are 240 surviving representatives. The largest $|C|+|J|$ is 15 and $|H|+|C|+|J|\le21$. All permutations on $U$ give 379,239 distinct labeled profiles.

Keep all complements. At each triple retain three copies outside $C$, two in $C\setminus J$ and just the $x$ copy in $J$, always nongreen. For each $e\notin H$ retain one nongreen extension by $\{x,a\}$ or $\{x,b\}$. The dominant families avoid $J$. The baseline becomes
$$L'=L-|Z\cap C|-|J|.$$
The complement requirements used earlier still hold with one copy. For example if red is forbidden on it and blue is allowed, baseline zero requires a blue copy and a red complement.

The [joint enumeration](one_pair.cpp) uses $L\le41$, hence union size at least 15. For each dominant pair, greedily pack the earlier length-two paths using all pairs before removing $H$. If $m$ paths are found, at least $m-|H|$ survive. This allows skipping profiles unless $|H|+|C|+|J|\ge L+m-26$. Try the greedy packing again with $H$ removed. There remain 4922 cases.

The [last check](pair_requirements.py) uses the same block twice. For each retained pair position, list the blocks that forbid red there at baseline. Include a required red complement whose index contains the pair. Also include a red dominant triple outside $C$ disjoint from the pair: at baseline all three copies are red, so one is disjoint from the retained position regardless of the choice between its two possible extensions. Do the same for blue. Each red and blue witness combination forces an extra loss in one of the two blocks or at the pair position. Build a three-element constraint on those positions. Disjoint constraints give a lower bound; otherwise branch on the three possible payments in an uncovered constraint, removing all constraints paid by that one position. No case admits a payment set of size $26-L'$.

### The capacity coincidence

Enlarge the three classes to maximal intersecting families. The preceding arguments exclude even a single transversal pair in any one of them. Now [Frankl and Wang, Theorem 1.9](https://arxiv.org/pdf/2605.08603) applies at rank four and order ten, since each covering number is at least three. The [rank-four formula](../stahl-four/pair_transversals.tex) gives at most
$$\binom93-\binom63-\binom53+\binom23+4+3=61$$
members per class. Thus even without charging any overlap the misses number at least
$$\binom{10}4-3\cdot61=27.$$

### Replay of the single-pair calculation

```bash
set -eo pipefail
work=$(mktemp -d)
python3 pair_profiles.py > "$work/profiles"
g++ -O3 -std=c++17 -Wall -Wextra one_pair.cpp -o "$work/check"
python3 nine_orbits.py | "$work/check" "$work/profiles" | python3 pair_requirements.py
```

Run the earlier checks as well. This is an exact computer-assisted proof in the unmarked problem. The last capacity step would leave only 34 sets at order eleven with four classes of covering number at least three, but the ten-point single-pair reduction uses the two other colors essentially.


## What remains at higher orders

For a smallest strict improvement strip stars and enlarge the remaining classes to maximal intersecting families. At order $n$ and mass $W$ put $b=n-7+W$, $A=\binom{n-1}3$, $M=A-\binom{n-5}3+1$ and $F=13n-69$. The number of classes with a transversal pair is at least
$$\left\lceil\frac{\binom n4+WA-26-bF}{M-F}\right\rceil.$$
This follows from Hilton–Milner and Frankl–Wang, and is positive on the entire remaining finite range. Thus the following reduction necessarily applies.

Take such a class, green, and a transversal $\{a,b'\}$. Write $V$ for the remaining points and fix the outer classes on four-sets of $V$. Green has no outer members. For every color $i$ let $W_i$ be the triples of $V$ meeting every outer member of $i$. In particular $W_{\rm green}$ is the whole triple layer.

**Exact extension rule.** For each color choose an intersecting subfamily $D_i\subset W_i$. Use that color on both copies of each member of $D_i$. Exclude every triple disjoint from some member of $D_i$. On the remaining triples of $W_i$ outside $D_i$, delete any subset, then choose one endpoint per connected component of the disjointness graph and use that endpoint throughout the component. Finally take every set containing both endpoints for every color whose outer members it meets.

Every choice is legal. Conversely start with any extension. Its doubles and singles have the stated compatibility, but some allowed traces might have been left empty, separating oppositely oriented components. This is why deletion precedes the component choices. Equivalently pick disjoint sets of single-copy positions with no disjointness edge crossing between the two endpoint choices. With this deletion option the representation is exhaustive, since only opposite copies at disjoint triples can conflict. Filling both-endpoint positions is always harmless. Minimizing the original positive-part cost in this representation is exact.

For two **unmarked** endpoints there is a useful lower bound before solving those coupled choices. Write $h$ for outer losses and $r_T$ for the number of nongreen colors with $T\in W_i$. Define $z_T=(1+e(T)-r_T)_+$ and $Z=\{T:z_T>0\}$. Contract the endpoints to a single point and drop green. Every available color can be used simultaneously on the new star, so $h+\sum z_T$ is the cost of a legal smaller palette with the same marks.

In the original instance green may repair a copy at each endpoint over $Z$. On a disjoint pair $T,T'$ it cannot repair both $a+T$ and $b'+T'$. Let $\nu$ be the maximum matching size in the bipartite graph on two copies of $Z$ with disjointness across. At most $2|Z|-\nu$ repairs are possible by König's theorem, with equality for green considered alone. Thus the original loss is at least
$$h+2\sum_{T\in Z}(z_T-1)+\nu.$$
The ignored both-endpoint losses can be added independently. At a first failure, Hall's theorem now forces a subfamily $X\subseteq Z$ with
$$|X|-|N_Z(X)|\ge1+\sum_{T\in Z}(z_T-1).$$
One can take $X$ intersecting: replace it by $X\setminus N_Z(X)$, whose neighbors all lie in $N_Z(X)\setminus X$. This is a quantitative version of the double-occupancy obstruction. It also records the limitation of the contraction: a large Hall deficiency need not admit simultaneous compatible choices for the other colors. For marked endpoints the exact extension rule still applies, but the identical-deficit calculation does not.

The [marked ten-point theorem](marked-ten.md#theorem) closes positive mass at ten by selecting colors according to residual demand. The [order and mass bounds](radius-core.md#residue-three) at 11–18 remain for the uniform lower bound.
