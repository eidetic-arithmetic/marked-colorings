# No unmarked improvement on 27 first occurs at order 19

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

All [nine profiles](radius-core.md#retaining-an-independent-set-in-the-price-calculation) are impossible. Consequently **18 points suffice** in the residue-three optimization, for zero weight. For marked inputs use the [corrected reduction](radius-core.md#residue-three). This is an upper bound on the size of a smallest witness. We still have to evaluate the smaller instances.

## A local cost for one transversal pair

Let $G$ be the graph of all transversal pairs. Only members independent in $G$ help cover its independent four-sets. Consider a class with unique transversal pair $uv$. Write $d$ for the smaller of the endpoint degrees in $G$, capped at five. In place of the allowance 119 for members off the pair we may use
$$119-\min(9(d-1),35).$$

Indeed, by the [unique pair argument](../stahl-four/twelve-one-mark.tex), the two links on the other 17 points are cross-intersecting triples with empty total intersection on both sides. Keep only triples giving independent members, obtaining two reduced links. Each uses at most $18-d$ points because all other neighbors of its endpoint are forbidden.

If one reduced link has empty intersection and is nonempty, place its support in a ground set of size $18-d$ within the 17 points. On the opposite side project **the full original link** onto this ground by intersecting each triple with it and taking all triple extensions there. Cross-intersection persists. For every point there is an original opposite triple avoiding it, and an extension still avoiding it. Also inject the support of the reduced opposite link into this ground fixing its overlap with the first reduced support. Add all its renamed triples. The injection exists by the separate support bound. Its new triples still meet every first-side triple because each original intersection lay in the fixed overlap. This extra operation preserves the reduced opposite count even if projection alone coalesces triples. Frankl's cross theorem on $18-d$ points now gives at most $9(18-d-4)+2$ in total.

Otherwise each reduced link is empty or has a common point. Each nonempty one must hit an original opposite triple missing that point, so contributes at most $\binom{16}2-\binom{13}2=42$. This gives the alternative 84.

## Deleting the cheaper endpoints

Choose the lower-degree endpoint of each unique pair. If there are $c$ such classes but only $j$ distinct choices, increase the independent-set guarantee $f$ of the pinned argument by $c-j$. Indeed all the chosen endpoints can be omitted in forming that set, using one point each. Charge the improved allowance once per distinct choice. Sort their original capped degrees.

At each stage use the pinned bound and the ordinary balanced clique envelope. Also delete the next chosen vertex of capped degree below five. If its current degree is $a$, the graph without it has at most $e-a$ edges for current budget $e$ and still contains the prescribed independent set. Four-sets through it contribute the independent triples on its nonneighbors, with the same edge budget. At the first step $a\ge1$ and if the chosen degree is at least two the triple budget drops by one more since the other endpoint has a second edge. Later allow any degree from zero up to the original bound. Take the minimum over degrees and the maximum with the direct estimates. All envelope lines are checked on every balanced partition by [endpoints.py](endpoints.py).

## The profile without single pairs

The ordinary deletion bound at a vertex of degree zero or one already exceeds the allowance. Thus minimum degree is at least two. Each of the three classes with no pair loses at least two of its 178 allowance. Indeed a transversal triple forces all extensions, at least two of which contain graph edges.

If there is no transversal triple, the following elementary bound suffices. Each triple has degree at most four by a member avoiding it. The maximum pair degree $p$ is thus at most 16 by a member avoiding the pair. Each vertex has degree at most $4p$, and the entire class has size at most $16p$. For $p\le11$ this suffices. Otherwise take a maximizing pair. Members avoiding it cover the graph of its $p$ extensions, of maximum degree four. If this graph has no cover of size at most three, it has at most 16 covers of size four by branching on the endpoints of an uncovered edge four times. Otherwise a three-cover must have all three degrees four since $p\ge12$. Every four-cover missing either of two specified degree-four vertices equals that vertex's neighborhood. Those containing both give at most 16 class members by the pair bound. Including the members through either original endpoint gives at most $8p+18\le146$.

Run the checker after the earlier profile enumeration. Its nine strictly positive margins are 3, 25, 17, 7, 9, 25, 31, 19 and 35.
