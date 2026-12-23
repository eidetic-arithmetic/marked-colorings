# Independent audit of the eleven-point, five-color marked residual

The input is the graph on all four-subsets of an eleven-point ground set, with adjacency meaning disjointness. A marked point x belongs to 120 of its 330 vertices. The required list size is two at vertices containing x and one at the other 210 vertices. Every list uses a palette of five names. Adjacent vertices must have disjoint lists.

The generator `experiment_residual.py` is correct for this problem. Its variables are indexed by vertex and color, with no auxiliaries: 330 times 5 = 1650. For a demanded list size d, the positive clauses on every (6-d)-subset of the five variables require at least d true variables, and the negative clauses on every (d+1)-subset require at most d. I independently checked all 32 truth assignments for d=1 and d=2. Each of the 5775 disjoint vertex pairs receives one negative binary clause per color. The base formula has 4110 cardinality clauses and 28875 adjacency clauses.

The three symmetry-breaking units are sound. The first vertex is {0,1,2,3} and has demand two. Globally permuting the palette makes its colors 0 and 1. The fixed disjoint vertex {4,5,6,7} has demand one, so its color is among the remaining three. Another global permutation fixing 0 and 1 makes this color 2. Thus every solution has a palette relabeling satisfying all three units. The resulting file has 32988 clauses: 3 unit, 30975 binary, 1200 ternary, 600 of length four, and 210 of length five.

I reconstructed the complete DIMACS sequence independently using tuple-valued vertices and ordinary set disjointness, rather than the generator's bit masks. The saved file agreed clause-for-clause, including its header and symmetry units.

To verify the infeasibility certificate, I wrote the separate standard C++ checker `check_drup.cpp`. It uses no SAT library. Every added proof clause C is accepted only when unit propagation on the original clauses and previously accepted additions, under the negation of every literal of C, produces a contradiction. Its propagation scans clauses containing newly falsified literals. Original and proved unit clauses are seeded on each propagation pass. The checker ignores deletion lines: every retained clause is an already verified consequence of the input, so retention is sound. It successfully checked 8961 RUP additions, ignored 11482 deletion records, and verified the final empty clause. This establishes UNSAT of the saved DIMACS formula.

The mathematical interface is exact in the needed direction. Any five intersecting families covering each four-set S at least 1+1_{x in S} times gives these lists by selecting exactly that many available names at each S. Independent trimming preserves disjointness of lists at disjoint four-sets. The CNF does not require that a color family be nonstar; hence its infeasibility excludes an even larger class than the first-failure residual requires. Relabel the ground set to make x=0, and then apply the palette symmetry above.

For the first-failure reduction at n=11, b=5 implies E=b+7-n=1. Nonnegative integral marks therefore consist of one marked point of weight one. The certificate excludes every such residual, independently of the number of Hilton--Milner-contained families. Conversely the residual obstruction on its own must not be stated as excluding b=6 or b=7; those require the other structural arguments.

Replay from this directory (Python 3.10+ and a C++17 compiler):

```
python3 verify_stahl_four.py
```

This decompresses the checked CNF and proof from `certificates/`, verifies their recorded SHA-256 digests, independently reconstructs the full initial formula, builds `check_drup.cpp` under the ignored `.build/` directory, replays the proof, and confirms that a deliberately invalid first proof clause is rejected. No SAT solver or third-party Python package is needed to verify the result. `python-sat` is needed only to repeat the search with the optional generator.

Observed output:

```
VERIFIED UNSAT: 1650 variables; 32988 input clauses; 8961 RUP additions; 11482 ignored deletions; final empty clause
```

The minimality proof in `Stahl-Four.tex` is adequate: removing q centered colors at a point gives a failure on n-1 points, and removing one centered color at every point when all centers occur gives a failure at q-1 after trimming surviving lists. For n=11 the lower ground sizes must be cited as known before concluding a particular chromatic number from exclusion of all first failures.


## Extended package

The original input audit above is now part of a 26-refutation package. Run `python3 verify_all.py` to verify the original one-mark formula, two one-hole orbits, two pair-loss orbits, nine pair-plus-hole orbits, five total-weight-two pair-loss orbits, and seven additive two-pair-loss orbits. Each component reconstructs its formulas independently from tuples and set intersections, checks all local cardinality assignments, validates the actual demands of the disjoint anchor vertices, and replays the archived clauses with `check_drup.cpp`. No verifier calls a SAT solver. The complete successful receipt is `verification-receipt.json`; each family of certificates also has its own report.

The additional mathematical consequences are proved in the corresponding TeX sections. In particular, the transfers to twelve and thirteen points use the saturated pair-transversal structure, Schrijver subgraphs, and the precise hypotheses of Frankl’s cross-intersection and Frankl–Wang’s covering-number theorems. The first-failure reduction now leaves nineteen sufficient tests, as recorded separately in `frontier.json`. Historical U3 rows in `certificates.json` retain their role as intermediate arithmetic inputs.
