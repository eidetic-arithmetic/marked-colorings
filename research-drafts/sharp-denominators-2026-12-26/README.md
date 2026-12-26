# Sharp denominators and prescribed fractions — research draft

26 December 2026 UTC. Exact source from Math checkpoint `5c4d7833eec64c3614aa95c1365febabb65be841` (12:41:31 UTC). The companion *The cost of a marked coloring* is by Nick Etz and Jason Gray; the original author statement is retained in [cost.tex](cost.tex). This is a source-only research draft, not a replacement for Paper I or a new Lean certification.

- [Theorem 14](sharp-denominator.tex): the leading constant for the largest reduced fractional chromatic denominator, largest first tight fold, and reciprocal of the least positive single-edge increase from an integer is 1/2 on the N log N scale.
- [Theorem 15](tensor-denominator.tex): the error improves to O(N) and the single-edge construction starts at fractional chromatic number exactly three. More precisely the logarithm of each extreme is N log N / 2 + O(N). Common rectangular tests preserve both coordinate sums and give an explicit least tight-fold multiple. 
- [Theorem 16](sparse-denominator.tex): every degree bound D tending to infinity retains the leading 1/2; fixed degree four gives at least 1/14 (not claimed sharp). For D > an absolute D0 and (D+1)^g <= N^(1/4), the stated sparse girth construction gives the bound with factor 1+9/(D-D0). In particular degree ceil(log N) permits the O(N) error and girth on the order log N/log log N, including the added edge.
- [Theorem 17](prescribed-denominator.tex): the least order to force a given reduced fraction p/Q is asymptotic to 2 log Q / log log Q, uniformly in p, even under any degree limit tending to infinity; the exact singleton is realized at multiples of Q.
- [Theorem 18](joint-denominator.tex): shared numerator tables attain the worst-case minimum order Θ(T + sqrt(t log(1+Q/t))), T log T=log Q, t=min(s,Q), and the leading constant 2T in the smaller numerator regime stated there (no degree bound).

[Exact source manifest](SOURCE-BLOBS.tsv) · [Checksums](SHA256SUMS) · [Verification](VERIFICATION.md)

Compile cost.tex with the five same-directory LaTeX inputs. No original PDF exists at this checkpoint. 
