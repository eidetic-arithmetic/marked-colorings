# Combining signed comparisons on disjoint blocks

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Two-block lift](Signing-Lifts.md#combining-systems-on-two-disjoint-blocks) · [Odd-circuit criterion](Odd-Circuit-Packing.md#the-packing-test) · [Signing costs](Signing-Costs.md#comparisons-can-be-made-on-any-pairs)

## An allocation criterion with an exact converse

Use a signed graph $G$ with nonnegative edge weights and minimum violation cost $R$. For $U\subseteq V$ put
$$
          \phi_G(U)=R(G[U])+\frac12 w(\delta U).
$$
A load vector $\mu\ge0$ of total $R$ is permitted when $\mu(U)\le\phi_G(U)$ for every $U$. One choice [allocates the payments](Signing-Lifts.md#a-graph-operation-with-free-choice-of-endpoints) of any minimizing assignment to their endpoints.

Replace each vertex by two copies. Lift an agreement to two agreements with corresponding ends and a disagreement to two agreements with opposite ends, each carrying half the old weight. Any reading of bits on these copies pays at least $\mu(U)$, where $U$ consists of vertices read differently on their two copies. **This property is equivalent to permission of $\mu$.** Indeed the minimum payment for this fixed $U$ is exactly $\phi_G(U)$. Interior edges of $U$ pay the old price on the first readings, each boundary edge pays half, and all other edges can have zero cost by using the same constant outside $U$.

## Any number of blocks

Split a ground into $t$ disjoint blocks of sizes $2a_1,\ldots,2a_t$. On block $j$ take representatives $A_{j,v}$ of complementary pairs of half-size subsets. Write $A_{j,v}^0=A_{j,v}$ and $A_{j,v}^1$ for its complement **inside the block**. We use vertices
$$
           X(v,\eta)=\bigcup_j A_{j,v_j}^{\eta_j},
           \qquad \eta\in\{0,1\}^t .
$$
A cell is indexed by the tuple $v$. Complementation preserves the cell and flips all orientation bits.

For each $j$ and fixed choices of the **other** indices and orientation bits, take a feasible signed comparison graph on the representatives of block $j$. Thus its minimum is attained by every point of that block. Allow the graph and weights to depend on all these fixed coordinates. For complementary choices of the other orientation bits use the same graph, counting this pair of choices just once. Choose a permitted load vector for it. Use the two-copy construction in that slice with the other blocks held fixed. It gives actual comparison edges modulo complementation, and on arbitrary comparisons we can later expand along shortest paths.

Each cell now carries weights on the edges of its own **orientation cube modulo antipodes**. The weight on the orbit of a direction-$j$ edge is the load of $v_j$ in the corresponding slice. Require that these weights have minimum cost $\lambda_v$ among antipodal binary functions on the orientation cube, attained by every coordinate. Equivalently, their total in each direction is $\lambda_v$ and every antipodal signing cuts weight at least $\lambda_v$.

**Product theorem.** All the lifted comparisons together have minimum $\sum_v\lambda_v$, attained by every point of the whole ground. Thus if the sum is positive and the total price of a target signing is less than three times this sum, the two-spare marked price follows.

Indeed in each slice the allocation criterion charges precisely the loads at the cells where flipping orientation $j$ changes the bit. Summing and regrouping by cell charges at least $\lambda_v$ there. A point in block $j$ pays zero in all other directions. In its own direction its two readings are opposite at every representative and its first readings minimize the old graph. Thus it attains the sum of the loads in that direction, which is $\sum_v\lambda_v$.

For instance take fixed graphs on the blocks of minimum one, with permitted loads $\mu_j$. Choose any orientation cube weighting with coordinate minima one. For a slice in direction $j$ scale its graph by the weight of the corresponding cube edge times $\prod_{i\ne j}\mu_i(v_i)$. This gives $\lambda_v=\prod_i\mu_i(v_i)$ and total minimum one. The general theorem also allows different graphs on parallel slices, and different orientation cube systems in different cells.

For two blocks the local condition is simply equality of the two loads. For three it amounts to choosing a nonnegative combination of shortest paths to antipodes. This changes at four.

## The sharp dimension for path mixtures

In the cube of dimension $t$ take weights on antipodal edge orbits such that the directional totals are $R>0$ and every antipodal signing changes on weight at least $R$. These weights are always mixtures of geodesics to antipodes **if and only if $t\le3$**, in the sense that for each $t\ge4$ there are exceptions. Indeed the projective graph has at most four vertices for $t\le3$, so [odd-circuit packing](Odd-Circuit-Packing.md#the-packing-test) applies. A circuit violating once in each coordinate is a geodesic after lifting. The one-dimensional case just uses a loop.

For $t=4$ represent each complementary pair by its member with last bit zero and write the three remaining bits as a number from 0 to 7, least significant bit first. Pairs at bitwise difference $1,2,4$ ask for agreement, those at difference $7$ for disagreement. Here difference means bitwise exclusive OR. Use the following weights, reading $ab$ as the edge between $a,b$.

| Weight | Edges |
|---|---|
| 2 | $01,25,37$ |
| 1 | $02,04,13,16,26,34,45,46,57,67$ |
| 0 | $07,15,23$ |

Each direction has total four. Switch the bits at $2,3,4,7$, reversing each request with one switched end. The three weight-two edges now ask for agreement, and the ten unit edges ask for disagreement. Contract the weight-two edges and the unit edges give exactly $K_5$.

One can enforce each weight-two agreement without increasing cost by changing one endpoint, since it has just two unit edges. Thus the minimum is the minimum number of agreeing pairs on five vertices, namely $R=4$. Every odd circuit in the support uses at least three unit edges, so $P\le10/3$. To attain this assign weight $1/3$ to each triangle of the contracted $K_5$, joining through the split vertices as needed. Each unit edge is used three times and each weight-two edge four times. Hence $P=10/3$ and the gap is $2/3$.

The constant bits after switching give an antipodal signing with cost $10<3R$. Every geodesic **on the positive support** changes color at least three times, since every unit edge changes color. This example concerns the allowed comparisons only. Admitting the unused edges gives additional paths.

For every additional coordinate, copy an old coordinate into the new one at each vertex of the full cube. For an old edge whose endpoints now differ in two bits use a two-step path, choosing the complementary path at the opposite edge. Use one step otherwise, and give every traversed edge the old weight, summing all occurrences on the quotient. This keeps every directional cost four. Restricting any new signing to the embedded old cube shows that the minimum stays four, since path cost dominates endpoint cost. Extend the target signing by ignoring the new coordinate. Its cost is still ten. A geodesic on the support projects, after removing the new step, to a geodesic on the old support with the same number of changes. This proves the asserted sharp boundary in all dimensions.

The [integer check](block_signing.py) exhausts the 128 signings up to global reversal at dimension four, verifies the switching and packing, and checks the iterated lift through dimension 100 on its support.
