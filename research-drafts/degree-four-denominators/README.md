# Every denominator at degree four and treewidth three

## Programmable interval (26 December 2026 UTC)

[Programming exact denominators at degree four](tight-amplifier-switch.md) and [exact supporting code](tight-amplifier-switch.py), from source checkpoint [b67ee39207](https://github.com/Jason1649/Math/commit/b67ee39207) (26 December 2026 02:45:31 UTC), pin `1c17c31dc86d8bd8aa60877ddbe7d28ecd139631`. Public release 26 December UTC. One planar 2-connected host on $14+75h$ vertices with a matching of $9h$ optional internal switches has exact allowances all integers in $[6,29\cdot2^h-23]$, with maximum degree four, treewidth at most three and pathwidth at most four, including the fully joined host. It proves that in the stated setting (switches away from the marks, full host degree four and planar or treewidth ≤3, and proper three-coloring with the marks equal) attaining allowances 1 and 2 forbids every higher allowance. The lower endpoint 2 remains open. See the [degree-five comparison](keyboard.md) and [common-neighborhood lemma](neighbors.md).

Fresh independent arithmetic replay of the switch-value interval recurrence through stage 12 checked 237174 integer targets; no gaps. This is not a full graph, planarity, treewidth or obstruction proof audit. The NetworkX source checker was not rerun.

## Earlier construction

Research draft, original proof checkpoint [aec765f364](https://github.com/Jason1649/Math/commit/aec765f364d359fca609746f5566f4c56a9c112c), 26 December 2026 02:36:32 UTC. Public release date 26 December 2026 UTC. Author's exact Markdown proof and Python checker: [tight-amplifier.md](tight-amplifier.md), [tight-amplifier.py](tight-amplifier.py); [earlier construction](amplifier.md). Source pin `14d4cf83792073c86fa94f1c0b28b3d5bb182447`.

For every positive integer q, the claimed theorem constructs a 2-connected planar graph G with marked nonadjacent a,b, both G and G+ab having maximum degree at most four, treewidth at most three and pathwidth at most four. The unjoined and joined fractional chromatic numbers are 3 and (3q+1)/q, respectively, with exact joined fold price 3s+ceil(s/q). The joined denominator is q and the least attaining fold q; the graph has 6h-11+3w vertices where h=floor(log2(q+3)) and w is the binary population count of q+3. This is a simultaneous degree/width result, not a triangle-free or subcubic result. It sharpens the earlier fixed-width construction; compare the public [planar paper](../../papers/01-fractional-chromatic-denominators/planar.tex).

Verification: a fresh independent integer-check of 132 sample construction graphs (q=1..128,256,2026,10^6,2^32-4) verified vertex count, the recurrence, degree bounds, nonadjacent degree-two marks, and connectivity after single vertex deletion. The original NetworkX script is preserved, but not freshly run because NetworkX was absent; do not infer independent planarity or treewidth certification from the integer-check. The proof uses explicit tetrahedral and unit pieces with decompositions. No independent full proof or Lean certification.

Exact source records are listed in SOURCE-BLOBS.tsv and checksums in SHA256SUMS.
