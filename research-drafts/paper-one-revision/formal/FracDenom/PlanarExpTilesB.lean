/-
Certified planar two-rail tiles for `PlanarExpEmbed.lean` (`Proposition~\ref{planar-exp}`).
Every tile fits in `[100, 900]^2` (pitch `M = 1000`, margin `B = 100`) and is kernel-certified
straight-line planar in `ℝ²` via `PlanarEmbed.checkIntEmbedding`.
-/
import FracDenom.PlanarEmbed

set_option linter.unusedSectionVars false

namespace FracDenom
namespace PlanarExpTiles

/-- Tile `topW1S0`: 30 vertices, 53 edges. -/
def topW1S0Coords : Fin 30 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (610, 622)
  | ⟨3, _⟩ => (335, 529)
  | ⟨4, _⟩ => (474, 578)
  | ⟨5, _⟩ => (430, 484)
  | ⟨6, _⟩ => (433, 513)
  | ⟨7, _⟩ => (538, 538)
  | ⟨8, _⟩ => (358, 309)
  | ⟨9, _⟩ => (514, 417)
  | ⟨10, _⟩ => (347, 414)
  | ⟨11, _⟩ => (100, 650)
  | ⟨12, _⟩ => (508, 747)
  | ⟨13, _⟩ => (249, 779)
  | ⟨14, _⟩ => (746, 778)
  | ⟨15, _⟩ => (900, 750)
  | ⟨16, _⟩ => (536, 679)
  | ⟨17, _⟩ => (100, 850)
  | ⟨18, _⟩ => (100, 750)
  | ⟨19, _⟩ => (500, 100)
  | ⟨20, _⟩ => (100, 350)
  | ⟨21, _⟩ => (318, 254)
  | ⟨22, _⟩ => (824, 813)
  | ⟨23, _⟩ => (824, 811)
  | ⟨24, _⟩ => (897, 700)
  | ⟨25, _⟩ => (899, 697)
  | ⟨26, _⟩ => (244, 820)
  | ⟨27, _⟩ => (370, 825)
  | ⟨28, _⟩ => (166, 756)
  | ⟨29, _⟩ => (155, 733)
  | _ => (0, 0)
def topW1S0Edges : List (Fin 30 × Fin 30) := [
  (0, 22), (0, 23), (1, 24), (1, 25), (2, 3), (2, 4), (2, 7), (2, 15),
  (2, 16), (3, 4), (3, 5), (3, 7), (3, 16), (5, 6), (5, 7), (5, 9),
  (5, 10), (6, 7), (7, 9), (8, 9), (8, 10), (8, 21), (9, 10), (9, 19),
  (10, 20), (11, 12), (11, 13), (11, 16), (12, 13), (12, 14), (12, 16), (13, 26),
  (13, 27), (13, 28), (13, 29), (14, 15), (14, 16), (14, 22), (14, 23), (15, 16),
  (15, 24), (15, 25), (17, 26), (17, 27), (18, 28), (18, 29), (19, 20), (19, 21),
  (20, 21), (22, 23), (24, 25), (26, 27), (28, 29)
]
def topW1S0Graph : SimpleGraph (Fin 30) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW1S0Edges ∨ (v, u) ∈ topW1S0Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW1S0_check : PlanarEmbed.checkIntEmbedding topW1S0Edges topW1S0Coords = true := by decide
lemma topW1S0_box : ∀ v : Fin 30, 100 ≤ (topW1S0Coords v).1 ∧ (topW1S0Coords v).1 ≤ 900 ∧ 100 ≤ (topW1S0Coords v).2 ∧ (topW1S0Coords v).2 ≤ 900 := by decide
lemma topW1S0_embed : PlanarEmbed.IsStraightLineEmbedding topW1S0Graph (fun v => PlanarEmbed.intToReal (topW1S0Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW1S0Edges topW1S0Coords (fun _ _ h => h.2) topW1S0_check
def topW1S0Proj : Fin 30 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 0)
  | ⟨12, _⟩ => (false, 1)
  | ⟨13, _⟩ => (false, 2)
  | ⟨14, _⟩ => (false, 0)
  | ⟨15, _⟩ => (false, 1)
  | ⟨16, _⟩ => (false, 2)
  | ⟨17, _⟩ => (false, 2)
  | ⟨18, _⟩ => (false, 2)
  | ⟨19, _⟩ => (true, 0)
  | ⟨20, _⟩ => (true, 1)
  | ⟨21, _⟩ => (true, 2)
  | ⟨22, _⟩ => (false, 1)
  | ⟨23, _⟩ => (false, 2)
  | ⟨24, _⟩ => (false, 2)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 0)
  | ⟨27, _⟩ => (false, 1)
  | ⟨28, _⟩ => (false, 0)
  | ⟨29, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topW1S0_W0 : Fin 30 := ⟨17, by decide⟩
abbrev topW1S0_W1 : Fin 30 := ⟨18, by decide⟩
abbrev topW1S0_R00 : Fin 30 := ⟨11, by decide⟩
abbrev topW1S0_X1 : Fin 30 := ⟨20, by decide⟩
abbrev topW1S0_X0 : Fin 30 := ⟨19, by decide⟩
abbrev topW1S0_E2 : Fin 30 := ⟨1, by decide⟩
abbrev topW1S0_R11 : Fin 30 := ⟨15, by decide⟩
abbrev topW1S0_E0 : Fin 30 := ⟨0, by decide⟩
def topW1S0_R0 : Fin 3 → Fin 30 | 0 => 11 | 1 => 12 | 2 => 13
def topW1S0_R1 : Fin 3 → Fin 30 | 0 => 14 | 1 => 15 | 2 => 16
def topW1S0_W : Fin 3 → Fin 30 | 0 => 19 | 1 => 20 | 2 => 21
def topW1S0_Rf : Fin 3 → Fin 30 | 0 => 8 | 1 => 9 | 2 => 10

/-- Tile `topW1E0`: 30 vertices, 53 edges. -/
def topW1E0Coords : Fin 30 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (626, 632)
  | ⟨3, _⟩ => (359, 544)
  | ⟨4, _⟩ => (494, 590)
  | ⟨5, _⟩ => (492, 522)
  | ⟨6, _⟩ => (477, 540)
  | ⟨7, _⟩ => (583, 566)
  | ⟨8, _⟩ => (514, 406)
  | ⟨9, _⟩ => (637, 494)
  | ⟨10, _⟩ => (420, 459)
  | ⟨11, _⟩ => (100, 650)
  | ⟨12, _⟩ => (510, 748)
  | ⟨13, _⟩ => (249, 779)
  | ⟨14, _⟩ => (748, 779)
  | ⟨15, _⟩ => (900, 750)
  | ⟨16, _⟩ => (543, 684)
  | ⟨17, _⟩ => (100, 850)
  | ⟨18, _⟩ => (100, 750)
  | ⟨19, _⟩ => (900, 350)
  | ⟨20, _⟩ => (100, 350)
  | ⟨21, _⟩ => (503, 370)
  | ⟨22, _⟩ => (825, 813)
  | ⟨23, _⟩ => (825, 811)
  | ⟨24, _⟩ => (897, 700)
  | ⟨25, _⟩ => (899, 697)
  | ⟨26, _⟩ => (244, 820)
  | ⟨27, _⟩ => (371, 825)
  | ⟨28, _⟩ => (166, 756)
  | ⟨29, _⟩ => (155, 733)
  | _ => (0, 0)
def topW1E0Edges : List (Fin 30 × Fin 30) := [
  (0, 22), (0, 23), (1, 24), (1, 25), (2, 3), (2, 4), (2, 7), (2, 15),
  (2, 16), (3, 4), (3, 5), (3, 7), (3, 16), (5, 6), (5, 7), (5, 9),
  (5, 10), (6, 7), (7, 9), (8, 9), (8, 10), (8, 21), (9, 10), (9, 19),
  (10, 20), (11, 12), (11, 13), (11, 16), (12, 13), (12, 14), (12, 16), (13, 26),
  (13, 27), (13, 28), (13, 29), (14, 15), (14, 16), (14, 22), (14, 23), (15, 16),
  (15, 24), (15, 25), (17, 26), (17, 27), (18, 28), (18, 29), (19, 20), (19, 21),
  (20, 21), (22, 23), (24, 25), (26, 27), (28, 29)
]
def topW1E0Graph : SimpleGraph (Fin 30) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW1E0Edges ∨ (v, u) ∈ topW1E0Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW1E0_check : PlanarEmbed.checkIntEmbedding topW1E0Edges topW1E0Coords = true := by decide
lemma topW1E0_box : ∀ v : Fin 30, 100 ≤ (topW1E0Coords v).1 ∧ (topW1E0Coords v).1 ≤ 900 ∧ 100 ≤ (topW1E0Coords v).2 ∧ (topW1E0Coords v).2 ≤ 900 := by decide
lemma topW1E0_embed : PlanarEmbed.IsStraightLineEmbedding topW1E0Graph (fun v => PlanarEmbed.intToReal (topW1E0Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW1E0Edges topW1E0Coords (fun _ _ h => h.2) topW1E0_check
def topW1E0Proj : Fin 30 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 0)
  | ⟨12, _⟩ => (false, 1)
  | ⟨13, _⟩ => (false, 2)
  | ⟨14, _⟩ => (false, 0)
  | ⟨15, _⟩ => (false, 1)
  | ⟨16, _⟩ => (false, 2)
  | ⟨17, _⟩ => (false, 2)
  | ⟨18, _⟩ => (false, 2)
  | ⟨19, _⟩ => (true, 0)
  | ⟨20, _⟩ => (true, 1)
  | ⟨21, _⟩ => (true, 2)
  | ⟨22, _⟩ => (false, 1)
  | ⟨23, _⟩ => (false, 2)
  | ⟨24, _⟩ => (false, 2)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 0)
  | ⟨27, _⟩ => (false, 1)
  | ⟨28, _⟩ => (false, 0)
  | ⟨29, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topW1E0_W0 : Fin 30 := ⟨17, by decide⟩
abbrev topW1E0_W1 : Fin 30 := ⟨18, by decide⟩
abbrev topW1E0_R00 : Fin 30 := ⟨11, by decide⟩
abbrev topW1E0_X1 : Fin 30 := ⟨20, by decide⟩
abbrev topW1E0_X0 : Fin 30 := ⟨19, by decide⟩
abbrev topW1E0_E2 : Fin 30 := ⟨1, by decide⟩
abbrev topW1E0_R11 : Fin 30 := ⟨15, by decide⟩
abbrev topW1E0_E0 : Fin 30 := ⟨0, by decide⟩
def topW1E0_R0 : Fin 3 → Fin 30 | 0 => 11 | 1 => 12 | 2 => 13
def topW1E0_R1 : Fin 3 → Fin 30 | 0 => 14 | 1 => 15 | 2 => 16
def topW1E0_W : Fin 3 → Fin 30 | 0 => 19 | 1 => 20 | 2 => 21
def topW1E0_Rf : Fin 3 → Fin 30 | 0 => 8 | 1 => 9 | 2 => 10

/-- Tile `topSel`: 21 vertices, 32 edges. -/
def topSelCoords : Fin 21 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (100, 650)
  | ⟨3, _⟩ => (536, 758)
  | ⟨4, _⟩ => (251, 783)
  | ⟨5, _⟩ => (775, 785)
  | ⟨6, _⟩ => (900, 750)
  | ⟨7, _⟩ => (642, 716)
  | ⟨8, _⟩ => (500, 100)
  | ⟨9, _⟩ => (100, 350)
  | ⟨10, _⟩ => (900, 350)
  | ⟨11, _⟩ => (100, 850)
  | ⟨12, _⟩ => (100, 750)
  | ⟨13, _⟩ => (835, 818)
  | ⟨14, _⟩ => (841, 815)
  | ⟨15, _⟩ => (899, 702)
  | ⟨16, _⟩ => (898, 701)
  | ⟨17, _⟩ => (240, 821)
  | ⟨18, _⟩ => (375, 824)
  | ⟨19, _⟩ => (166, 758)
  | ⟨20, _⟩ => (155, 737)
  | _ => (0, 0)
def topSelEdges : List (Fin 21 × Fin 21) := [
  (0, 13), (0, 14), (1, 15), (1, 16), (2, 3), (2, 4), (2, 7), (3, 4),
  (3, 5), (3, 7), (4, 17), (4, 18), (4, 19), (4, 20), (5, 6), (5, 7),
  (5, 13), (5, 14), (6, 7), (6, 15), (6, 16), (8, 9), (8, 10), (9, 10),
  (11, 17), (11, 18), (12, 19), (12, 20), (13, 14), (15, 16), (17, 18), (19, 20)
]
def topSelGraph : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topSelEdges ∨ (v, u) ∈ topSelEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topSel_check : PlanarEmbed.checkIntEmbedding topSelEdges topSelCoords = true := by decide
lemma topSel_box : ∀ v : Fin 21, 100 ≤ (topSelCoords v).1 ∧ (topSelCoords v).1 ≤ 900 ∧ 100 ≤ (topSelCoords v).2 ∧ (topSelCoords v).2 ≤ 900 := by decide
lemma topSel_embed : PlanarEmbed.IsStraightLineEmbedding topSelGraph (fun v => PlanarEmbed.intToReal (topSelCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topSelEdges topSelCoords (fun _ _ h => h.2) topSel_check
def topSelProj : Fin 21 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (true, 0)
  | ⟨9, _⟩ => (true, 1)
  | ⟨10, _⟩ => (true, 2)
  | ⟨11, _⟩ => (false, 2)
  | ⟨12, _⟩ => (false, 2)
  | ⟨13, _⟩ => (false, 1)
  | ⟨14, _⟩ => (false, 2)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (false, 0)
  | ⟨17, _⟩ => (false, 0)
  | ⟨18, _⟩ => (false, 1)
  | ⟨19, _⟩ => (false, 0)
  | ⟨20, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topSel_W0 : Fin 21 := ⟨11, by decide⟩
abbrev topSel_W1 : Fin 21 := ⟨12, by decide⟩
abbrev topSel_R00 : Fin 21 := ⟨2, by decide⟩
abbrev topSel_S1 : Fin 21 := ⟨9, by decide⟩
abbrev topSel_S0 : Fin 21 := ⟨8, by decide⟩
abbrev topSel_S2 : Fin 21 := ⟨10, by decide⟩
abbrev topSel_E2 : Fin 21 := ⟨1, by decide⟩
abbrev topSel_R11 : Fin 21 := ⟨6, by decide⟩
abbrev topSel_E0 : Fin 21 := ⟨0, by decide⟩
def topSel_R0 : Fin 3 → Fin 21 | 0 => 2 | 1 => 3 | 2 => 4
def topSel_R1 : Fin 3 → Fin 21 | 0 => 5 | 1 => 6 | 2 => 7
def topSel_S : Fin 3 → Fin 21 | 0 => 8 | 1 => 9 | 2 => 10

/-- Tile `topW0S1`: 27 vertices, 47 edges. -/
def topW0S1Coords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (555, 567)
  | ⟨3, _⟩ => (264, 521)
  | ⟨4, _⟩ => (395, 510)
  | ⟨5, _⟩ => (366, 314)
  | ⟨6, _⟩ => (372, 447)
  | ⟨7, _⟩ => (540, 415)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (497, 746)
  | ⟨10, _⟩ => (250, 780)
  | ⟨11, _⟩ => (742, 772)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (508, 668)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (100, 350)
  | ⟨17, _⟩ => (500, 100)
  | ⟨18, _⟩ => (324, 253)
  | ⟨19, _⟩ => (822, 808)
  | ⟨20, _⟩ => (820, 811)
  | ⟨21, _⟩ => (899, 698)
  | ⟨22, _⟩ => (898, 699)
  | ⟨23, _⟩ => (243, 820)
  | ⟨24, _⟩ => (369, 822)
  | ⟨25, _⟩ => (170, 751)
  | ⟨26, _⟩ => (156, 731)
  | _ => (0, 0)
def topW0S1Edges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 6), (2, 7),
  (2, 12), (2, 13), (3, 4), (3, 13), (4, 6), (5, 6), (5, 7), (5, 18),
  (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13), (11, 19),
  (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25), (15, 26),
  (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topW0S1Graph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW0S1Edges ∨ (v, u) ∈ topW0S1Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW0S1_check : PlanarEmbed.checkIntEmbedding topW0S1Edges topW0S1Coords = true := by decide
lemma topW0S1_box : ∀ v : Fin 27, 100 ≤ (topW0S1Coords v).1 ∧ (topW0S1Coords v).1 ≤ 900 ∧ 100 ≤ (topW0S1Coords v).2 ∧ (topW0S1Coords v).2 ≤ 900 := by decide
lemma topW0S1_embed : PlanarEmbed.IsStraightLineEmbedding topW0S1Graph (fun v => PlanarEmbed.intToReal (topW0S1Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW0S1Edges topW0S1Coords (fun _ _ h => h.2) topW0S1_check
def topW0S1Proj : Fin 27 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 0)
  | ⟨12, _⟩ => (false, 1)
  | ⟨13, _⟩ => (false, 2)
  | ⟨14, _⟩ => (false, 2)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (true, 0)
  | ⟨17, _⟩ => (true, 1)
  | ⟨18, _⟩ => (true, 2)
  | ⟨19, _⟩ => (false, 1)
  | ⟨20, _⟩ => (false, 2)
  | ⟨21, _⟩ => (false, 2)
  | ⟨22, _⟩ => (false, 0)
  | ⟨23, _⟩ => (false, 0)
  | ⟨24, _⟩ => (false, 1)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topW0S1_W0 : Fin 27 := ⟨14, by decide⟩
abbrev topW0S1_W1 : Fin 27 := ⟨15, by decide⟩
abbrev topW0S1_R00 : Fin 27 := ⟨8, by decide⟩
abbrev topW0S1_X0 : Fin 27 := ⟨16, by decide⟩
abbrev topW0S1_X1 : Fin 27 := ⟨17, by decide⟩
abbrev topW0S1_E2 : Fin 27 := ⟨1, by decide⟩
abbrev topW0S1_R11 : Fin 27 := ⟨12, by decide⟩
abbrev topW0S1_E0 : Fin 27 := ⟨0, by decide⟩
def topW0S1_R0 : Fin 3 → Fin 27 | 0 => 8 | 1 => 9 | 2 => 10
def topW0S1_R1 : Fin 3 → Fin 27 | 0 => 11 | 1 => 12 | 2 => 13
def topW0S1_W : Fin 3 → Fin 27 | 0 => 16 | 1 => 17 | 2 => 18
def topW0S1_Rf : Fin 3 → Fin 27 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `topS1E1`: 30 vertices, 52 edges. -/
def topS1E1Coords : Fin 30 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (659, 551)
  | ⟨3, _⟩ => (455, 405)
  | ⟨4, _⟩ => (560, 478)
  | ⟨5, _⟩ => (519, 307)
  | ⟨6, _⟩ => (530, 251)
  | ⟨7, _⟩ => (594, 380)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (511, 740)
  | ⟨10, _⟩ => (250, 781)
  | ⟨11, _⟩ => (757, 766)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (563, 645)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (508, 231)
  | ⟨18, _⟩ => (500, 100)
  | ⟨19, _⟩ => (492, 262)
  | ⟨20, _⟩ => (829, 805)
  | ⟨21, _⟩ => (830, 807)
  | ⟨22, _⟩ => (899, 697)
  | ⟨23, _⟩ => (898, 700)
  | ⟨24, _⟩ => (239, 817)
  | ⟨25, _⟩ => (374, 822)
  | ⟨26, _⟩ => (169, 751)
  | ⟨27, _⟩ => (153, 734)
  | ⟨28, _⟩ => (720, 262)
  | ⟨29, _⟩ => (754, 344)
  | _ => (0, 0)
def topS1E1Edges : List (Fin 30 × Fin 30) := [
  (0, 20), (0, 21), (1, 22), (1, 23), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 19),
  (6, 7), (6, 17), (7, 18), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 24), (10, 25), (10, 26), (10, 27), (11, 12), (11, 13), (11, 20),
  (11, 21), (12, 13), (12, 22), (12, 23), (14, 24), (14, 25), (15, 26), (15, 27),
  (16, 28), (16, 29), (17, 18), (17, 19), (18, 19), (18, 28), (18, 29), (20, 21),
  (22, 23), (24, 25), (26, 27), (28, 29)
]
def topS1E1Graph : SimpleGraph (Fin 30) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topS1E1Edges ∨ (v, u) ∈ topS1E1Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topS1E1_check : PlanarEmbed.checkIntEmbedding topS1E1Edges topS1E1Coords = true := by decide
lemma topS1E1_box : ∀ v : Fin 30, 100 ≤ (topS1E1Coords v).1 ∧ (topS1E1Coords v).1 ≤ 900 ∧ 100 ≤ (topS1E1Coords v).2 ∧ (topS1E1Coords v).2 ≤ 900 := by decide
lemma topS1E1_embed : PlanarEmbed.IsStraightLineEmbedding topS1E1Graph (fun v => PlanarEmbed.intToReal (topS1E1Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topS1E1Edges topS1E1Coords (fun _ _ h => h.2) topS1E1_check
def topS1E1Proj : Fin 30 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 0)
  | ⟨12, _⟩ => (false, 1)
  | ⟨13, _⟩ => (false, 2)
  | ⟨14, _⟩ => (false, 2)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (true, 1)
  | ⟨17, _⟩ => (true, 0)
  | ⟨18, _⟩ => (true, 1)
  | ⟨19, _⟩ => (true, 2)
  | ⟨20, _⟩ => (false, 1)
  | ⟨21, _⟩ => (false, 2)
  | ⟨22, _⟩ => (false, 2)
  | ⟨23, _⟩ => (false, 0)
  | ⟨24, _⟩ => (false, 0)
  | ⟨25, _⟩ => (false, 1)
  | ⟨26, _⟩ => (false, 0)
  | ⟨27, _⟩ => (false, 1)
  | ⟨28, _⟩ => (true, 2)
  | ⟨29, _⟩ => (true, 0)
  | _ => (false, 0)
abbrev topS1E1_W0 : Fin 30 := ⟨14, by decide⟩
abbrev topS1E1_W1 : Fin 30 := ⟨15, by decide⟩
abbrev topS1E1_R00 : Fin 30 := ⟨8, by decide⟩
abbrev topS1E1_X1 : Fin 30 := ⟨18, by decide⟩
abbrev topS1E1_XE : Fin 30 := ⟨16, by decide⟩
abbrev topS1E1_E2 : Fin 30 := ⟨1, by decide⟩
abbrev topS1E1_R11 : Fin 30 := ⟨12, by decide⟩
abbrev topS1E1_E0 : Fin 30 := ⟨0, by decide⟩
def topS1E1_R0 : Fin 3 → Fin 30 | 0 => 8 | 1 => 9 | 2 => 10
def topS1E1_R1 : Fin 3 → Fin 30 | 0 => 11 | 1 => 12 | 2 => 13
def topS1E1_W : Fin 3 → Fin 30 | 0 => 17 | 1 => 18 | 2 => 19
def topS1E1_Rf : Fin 3 → Fin 30 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `topEndPin`: 27 vertices, 48 edges. -/
def topEndPinCoords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (561, 616)
  | ⟨3, _⟩ => (265, 527)
  | ⟨4, _⟩ => (410, 574)
  | ⟨5, _⟩ => (259, 471)
  | ⟨6, _⟩ => (237, 440)
  | ⟨7, _⟩ => (389, 506)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (500, 746)
  | ⟨10, _⟩ => (249, 777)
  | ⟨11, _⟩ => (742, 773)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (514, 678)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (203, 427)
  | ⟨17, _⟩ => (100, 350)
  | ⟨18, _⟩ => (205, 446)
  | ⟨19, _⟩ => (820, 811)
  | ⟨20, _⟩ => (824, 811)
  | ⟨21, _⟩ => (897, 700)
  | ⟨22, _⟩ => (899, 698)
  | ⟨23, _⟩ => (240, 815)
  | ⟨24, _⟩ => (373, 824)
  | ⟨25, _⟩ => (167, 752)
  | ⟨26, _⟩ => (154, 735)
  | _ => (0, 0)
def topEndPinEdges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 16),
  (5, 18), (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10),
  (9, 11), (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13),
  (11, 19), (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25),
  (15, 26), (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topEndPinGraph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topEndPinEdges ∨ (v, u) ∈ topEndPinEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topEndPin_check : PlanarEmbed.checkIntEmbedding topEndPinEdges topEndPinCoords = true := by decide
lemma topEndPin_box : ∀ v : Fin 27, 100 ≤ (topEndPinCoords v).1 ∧ (topEndPinCoords v).1 ≤ 900 ∧ 100 ≤ (topEndPinCoords v).2 ∧ (topEndPinCoords v).2 ≤ 900 := by decide
lemma topEndPin_embed : PlanarEmbed.IsStraightLineEmbedding topEndPinGraph (fun v => PlanarEmbed.intToReal (topEndPinCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topEndPinEdges topEndPinCoords (fun _ _ h => h.2) topEndPin_check
def topEndPinProj : Fin 27 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 0)
  | ⟨12, _⟩ => (false, 1)
  | ⟨13, _⟩ => (false, 2)
  | ⟨14, _⟩ => (false, 2)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (true, 0)
  | ⟨17, _⟩ => (true, 1)
  | ⟨18, _⟩ => (true, 2)
  | ⟨19, _⟩ => (false, 1)
  | ⟨20, _⟩ => (false, 2)
  | ⟨21, _⟩ => (false, 2)
  | ⟨22, _⟩ => (false, 0)
  | ⟨23, _⟩ => (false, 0)
  | ⟨24, _⟩ => (false, 1)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topEndPin_W0 : Fin 27 := ⟨14, by decide⟩
abbrev topEndPin_W1 : Fin 27 := ⟨15, by decide⟩
abbrev topEndPin_R00 : Fin 27 := ⟨8, by decide⟩
abbrev topEndPin_X1 : Fin 27 := ⟨17, by decide⟩
abbrev topEndPin_E2 : Fin 27 := ⟨1, by decide⟩
abbrev topEndPin_R11 : Fin 27 := ⟨12, by decide⟩
abbrev topEndPin_E0 : Fin 27 := ⟨0, by decide⟩
def topEndPin_R0 : Fin 3 → Fin 27 | 0 => 8 | 1 => 9 | 2 => 10
def topEndPin_R1 : Fin 3 → Fin 27 | 0 => 11 | 1 => 12 | 2 => 13
def topEndPin_W : Fin 3 → Fin 27 | 0 => 16 | 1 => 17 | 2 => 18
def topEndPin_Rf : Fin 3 → Fin 27 | 0 => 5 | 1 => 6 | 2 => 7

end PlanarExpTiles
end FracDenom
