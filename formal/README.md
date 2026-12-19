# Lean library for marked colorings

[Paper](../papers/01-fractional-chromatic-denominators/Superexponential-Denominators-of-Fractional-Chromatic-Numbers.pdf) · [Proof map](../papers/01-fractional-chromatic-denominators/PROOF-AUDIT.md) · [Library root](FracDenom.lean) · [Audit](Audit.lean) · [Receipt](AXIOM-AUDIT.txt)

The package uses Lean 4.36.0 and Mathlib v4.36.0. The namespace is `FracDenom`. The proof map links each numbered result to its source statements. In the library, [Paper.lean](FracDenom/Paper.lean) collects the base-six versions of A–C. The sharper constants, planar realizations, and integral and fractional extension results are included through [V2.lean](FracDenom/V2.lean).

## Definitions to check first

- [Defs](FracDenom/Defs.lean) defines a fractional coloring by nonnegative weights on finite vertex sets. The weights vanish off independent sets and cover each vertex to total weight at least one. The fractional chromatic number is the infimum of the weights of all such colorings. [Basic](FracDenom/Basic.lean) proves attainment and defines the two-mark event.
- [IntegralDefs](FracDenom/IntegralDefs.lean) uses multiplicities of independent sets. [Fold](FracDenom/Fold.lean) assigns a set of exactly the specified size to each vertex and requires disjointness along edges. [Pattern](FracDenom/Pattern.lean) specifies memberships of the symbols on one vertex. [Law](FracDenom/Law.lean) integrates an arbitrary function of the resulting bits.
- [Sectors](FracDenom/Sectors.lean) specifies trials. [Direct](FracDenom/Direct.lean) constructs the three-sector graph. [LawTransfer](FracDenom/LawTransfer.lean) and [WordTransfer](FracDenom/WordTransfer.lean) give both directions for the entire observation. [HigherLaws](FracDenom/HigherLaws.lean) retains them when changing the integer base.
- [PlanarEmbed](FracDenom/PlanarEmbed.lean) specifies geometric planarity. [PlanarSuperexpEndToEnd](FracDenom/PlanarSuperexpEndToEnd.lean) constructs the planar denominator examples with a reserved edge. [OddPolygon](FracDenom/OddPolygon.lean) identifies the shortest odd cycle responsible for a nonintegral outerplanar value.
- [ThetaStrong](FracDenom/ThetaStrong.lean) proves the two-connected subcubic bound with a switch at nine quarters, at every sufficiently large order. [ThetaWindow](FracDenom/ThetaWindow.lean) gives the exact four-port test, [ThetaSignal](FracDenom/ThetaSignal.lean) recovers the common symbols, and [ThetaPlane](FracDenom/ThetaPlane.lean) supplies simultaneous drawings. [TwoEdges](FracDenom/TwoEdges.lean) handles a cut of two edges at arbitrary prices. [EarOutput](FracDenom/EarOutput.lean) attains the prescribed vertex count with an additional path.
- [LadderEnd](FracDenom/LadderEnd.lean) gives the uniform bounds with arbitrary prescribed girth. [LadderChoice](FracDenom/LadderChoice.lean) treats two matchings with lists. [LadderScale](FracDenom/LadderScale.lean) gives the exact multiplicity for the transfer on named symbols.
- [DiagramIff](FracDenom/DiagramIff.lean) concerns simultaneous count images. [ProductSpace](FracDenom/ProductSpace.lean) defines a product of palettes. [FullTable](FracDenom/FullTable.lean) and [FullNamed](FracDenom/FullNamed.lean) relate histograms to actual assignments on the marks.
- [Completion](FracDenom/Completion.lean) and [CompletionPieces](FracDenom/CompletionPieces.lean) treat a prescribed partial coloring with integer demands. [ReleaseTest](FracDenom/ReleaseTest.lean) gives the effective cutoff for permanent extension.
- [Across](FracDenom/Across.lean) records all prices with the actual fold as grade. [AcrossEnvelope](FracDenom/AcrossEnvelope.lean) minimizes the spectrum subject to positive requirements. [AcrossCharacter](FracDenom/AcrossCharacter.lean) gives the product test for complete spectra.
- [SharedProgram](FracDenom/SharedProgram.lean) specifies the ordered tests. [SharedRate](FracDenom/SharedRate.lean) proves the two order bounds and [SharedPrice](FracDenom/SharedPrice.lean) proves necessity. [SharedTransfer](FracDenom/SharedTransfer.lean) retains the entire law for ordinary graph inputs.
- [TwoMeet](FracDenom/TwoMeet.lean) treats simultaneous overlap intervals. [TwoSpectrum](FracDenom/TwoSpectrum.lean) recovers every price from the first optimum, and [TwoArc](FracDenom/TwoArc.lean) proves uniqueness at the least order for a forced event. [TwoOptimal](FracDenom/TwoOptimal.lean) gives sharp constructions. [TwoFrontier](FracDenom/TwoFrontier.lean) classifies maximal spectra under an exact order or an upper bound.
- [ExcessOpt](FracDenom/ExcessOpt.lean) and [ExcessLower](FracDenom/ExcessLower.lean) bound the numerator above two in terms of the cycle rank and attain the order of its logarithm. [ExcessSharp](FracDenom/ExcessSharp.lean) gives the sharp cutoff for the fold, with [ExcessCancel](FracDenom/ExcessCancel.lean) treating the bipartite case on named lists. [SweepPlane](FracDenom/SweepPlane.lean) proves the plane girth inequality by counting labels from binary circulations. [SweepUpper](FracDenom/SweepUpper.lean) applies it to both denominators and price separation.
- [StretchRoad](FracDenom/StretchRoad.lean) defines uniform subdivisions. [StretchSpectrum](FracDenom/StretchSpectrum.lean) gives the integral laws, [StretchLaw](FracDenom/StretchLaw.lean) the price at odd lengths, and [StretchExact](FracDenom/StretchExact.lean) the criterion for zero deficit. [StretchOrders](FracDenom/StretchOrders.lean) gives a uniform period at all excesses. [StretchClique](FracDenom/StretchClique.lean) treats every length on complete graphs and [StretchTransient](FracDenom/StretchTransient.lean) proves the exact onset on odd cliques.
- [SpokeLists](FracDenom/SpokeLists.lean) and [SpokeCopies](FracDenom/SpokeCopies.lean) give two colorings on complementary alphabets. [SpokeDifference](FracDenom/SpokeDifference.lean) compares two inverse prices and [SpokeSharp](FracDenom/SpokeSharp.lean) gives both lower bounds at every admissible order. [BallRank](FracDenom/BallRank.lean) bounds cycle rank after deletion of balls, [BallCost](FracDenom/BallCost.lean) treats the price, fixed events, and positive rises, and [BallSharp](FracDenom/BallSharp.lean) gives the matching upper bounds for apex graphs.

## Reproduction

The full command from the repository root is `bash scripts/verify.sh`. With an existing link from `formal/.lake/packages` to a built set of the pinned dependencies, use `bash scripts/verify.sh --shared-cache` to skip the download. Both modes rebuild the project as needed, verify the receipt, and run the same replay.

From this directory, the individual commands for an ordinary standalone checkout are

```sh
lake exe cache get
lake build
lake env lean Audit.lean > /tmp/marked-colorings-audit.txt
python3 ../scripts/check_axioms.py /tmp/marked-colorings-audit.txt
ulimit -s 65536
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) prints the axiom dependencies of the selected statements. [Replay.lean](Replay.lean) starts with the pinned Mathlib environment, recursively reads the complete local import closure, and replays its logical declarations with Lean's kernel. It follows dependencies, including proof auxiliaries, and rejects an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It excludes compiler-generated unsafe implementations of constructor indices and recursive executables. Their logical declarations are checked. The verification script also checks replay coverage against the manifest. This is a second pass with Lean's kernel, with the pinned dependencies as the imported base.

The logical library contains no admitted proof, custom axiom, or use of native decision procedures. The proof map describes the scope of the statements. Bibliographic priority, complexity-theoretic terminology, and the interpretation of the formal definitions still require a reader's judgment.
