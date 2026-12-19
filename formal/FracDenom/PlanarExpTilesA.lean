/-
Certified planar two-rail tiles for `PlanarExpEmbed.lean` (`Proposition~\ref{planar-exp}`).
Every tile fits in `[100, 900]^2` (pitch `M = 1000`, margin `B = 100`) and is kernel-certified
straight-line planar in `ℝ²` via `PlanarEmbed.checkIntEmbedding`.
-/
import FracDenom.PlanarEmbed

set_option linter.unusedSectionVars false

namespace FracDenom
namespace PlanarExpTiles

/-- Tile `topStart`: 18 vertices, 29 edges. -/
def topStartCoords : Fin 18 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (661, 233)
  | ⟨3, _⟩ => (500, 100)
  | ⟨4, _⟩ => (578, 168)
  | ⟨5, _⟩ => (790, 603)
  | ⟨6, _⟩ => (900, 750)
  | ⟨7, _⟩ => (750, 465)
  | ⟨8, _⟩ => (650, 100)
  | ⟨9, _⟩ => (350, 100)
  | ⟨10, _⟩ => (842, 727)
  | ⟨11, _⟩ => (848, 724)
  | ⟨12, _⟩ => (899, 702)
  | ⟨13, _⟩ => (898, 701)
  | ⟨14, _⟩ => (719, 300)
  | ⟨15, _⟩ => (678, 209)
  | ⟨16, _⟩ => (465, 171)
  | ⟨17, _⟩ => (555, 308)
  | _ => (0, 0)
def topStartEdges : List (Fin 18 × Fin 18) := [
  (0, 10), (0, 11), (1, 12), (1, 13), (2, 3), (2, 4), (2, 7), (2, 14),
  (2, 15), (3, 4), (3, 5), (3, 7), (3, 16), (3, 17), (5, 6), (5, 7),
  (5, 10), (5, 11), (6, 7), (6, 12), (6, 13), (8, 14), (8, 15), (9, 16),
  (9, 17), (10, 11), (12, 13), (14, 15), (16, 17)
]
def topStartGraph : SimpleGraph (Fin 18) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topStartEdges ∨ (v, u) ∈ topStartEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topStart_check : PlanarEmbed.checkIntEmbedding topStartEdges topStartCoords = true := by decide
lemma topStart_box : ∀ v : Fin 18, 100 ≤ (topStartCoords v).1 ∧ (topStartCoords v).1 ≤ 900 ∧ 100 ≤ (topStartCoords v).2 ∧ (topStartCoords v).2 ≤ 900 := by decide
lemma topStart_embed : PlanarEmbed.IsStraightLineEmbedding topStartGraph (fun v => PlanarEmbed.intToReal (topStartCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topStartEdges topStartCoords (fun _ _ h => h.2) topStart_check
def topStartProj : Fin 18 → Bool × Fin 3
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
  | ⟨10, _⟩ => (false, 1)
  | ⟨11, _⟩ => (false, 2)
  | ⟨12, _⟩ => (false, 2)
  | ⟨13, _⟩ => (false, 0)
  | ⟨14, _⟩ => (false, 1)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (false, 2)
  | ⟨17, _⟩ => (false, 0)
  | _ => (false, 0)
abbrev topStart_S2 : Fin 18 := ⟨9, by decide⟩
abbrev topStart_R01 : Fin 18 := ⟨3, by decide⟩
abbrev topStart_S0 : Fin 18 := ⟨8, by decide⟩
abbrev topStart_E2 : Fin 18 := ⟨1, by decide⟩
abbrev topStart_R11 : Fin 18 := ⟨6, by decide⟩
abbrev topStart_E0 : Fin 18 := ⟨0, by decide⟩
def topStart_R0 : Fin 3 → Fin 18 | 0 => 2 | 1 => 3 | 2 => 4
def topStart_R1 : Fin 3 → Fin 18 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `botStart`: 21 vertices, 35 edges. -/
def botStartCoords : Fin 21 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 150)
  | ⟨1, _⟩ => (900, 350)
  | ⟨2, _⟩ => (500, 900)
  | ⟨3, _⟩ => (650, 900)
  | ⟨4, _⟩ => (350, 900)
  | ⟨5, _⟩ => (673, 568)
  | ⟨6, _⟩ => (606, 731)
  | ⟨7, _⟩ => (878, 235)
  | ⟨8, _⟩ => (900, 250)
  | ⟨9, _⟩ => (857, 310)
  | ⟨10, _⟩ => (793, 404)
  | ⟨11, _⟩ => (831, 314)
  | ⟨12, _⟩ => (707, 466)
  | ⟨13, _⟩ => (888, 194)
  | ⟨14, _⟩ => (888, 190)
  | ⟨15, _⟩ => (899, 297)
  | ⟨16, _⟩ => (897, 297)
  | ⟨17, _⟩ => (554, 818)
  | ⟨18, _⟩ => (553, 816)
  | ⟨19, _⟩ => (693, 695)
  | ⟨20, _⟩ => (614, 807)
  | _ => (0, 0)
def botStartEdges : List (Fin 21 × Fin 21) := [
  (0, 13), (0, 14), (1, 15), (1, 16), (2, 17), (2, 18), (3, 19), (3, 20),
  (4, 5), (4, 6), (4, 12), (5, 6), (5, 10), (5, 12), (6, 17), (6, 18),
  (6, 19), (6, 20), (7, 8), (7, 9), (7, 11), (7, 13), (7, 14), (8, 9),
  (8, 15), (8, 16), (9, 10), (9, 11), (10, 11), (10, 12), (11, 12), (13, 14),
  (15, 16), (17, 18), (19, 20)
]
def botStartGraph : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ botStartEdges ∨ (v, u) ∈ botStartEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma botStart_check : PlanarEmbed.checkIntEmbedding botStartEdges botStartCoords = true := by decide
lemma botStart_box : ∀ v : Fin 21, 100 ≤ (botStartCoords v).1 ∧ (botStartCoords v).1 ≤ 900 ∧ 100 ≤ (botStartCoords v).2 ∧ (botStartCoords v).2 ≤ 900 := by decide
lemma botStart_embed : PlanarEmbed.IsStraightLineEmbedding botStartGraph (fun v => PlanarEmbed.intToReal (botStartCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck botStartEdges botStartCoords (fun _ _ h => h.2) botStart_check
def botStartProj : Fin 21 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 2)
  | ⟨3, _⟩ => (false, 2)
  | ⟨4, _⟩ => (false, 0)
  | ⟨5, _⟩ => (false, 1)
  | ⟨6, _⟩ => (false, 2)
  | ⟨7, _⟩ => (false, 0)
  | ⟨8, _⟩ => (false, 1)
  | ⟨9, _⟩ => (false, 2)
  | ⟨10, _⟩ => (false, 0)
  | ⟨11, _⟩ => (false, 1)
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
abbrev botStart_E0 : Fin 21 := ⟨0, by decide⟩
abbrev botStart_R11 : Fin 21 := ⟨8, by decide⟩
abbrev botStart_E2 : Fin 21 := ⟨1, by decide⟩
abbrev botStart_N2 : Fin 21 := ⟨3, by decide⟩
abbrev botStart_N1 : Fin 21 := ⟨2, by decide⟩
abbrev botStart_R00 : Fin 21 := ⟨4, by decide⟩
def botStart_R0 : Fin 3 → Fin 21 | 0 => 4 | 1 => 5 | 2 => 6
def botStart_R1 : Fin 3 → Fin 21 | 0 => 7 | 1 => 8 | 2 => 9

/-- Tile `topRail`: 18 vertices, 29 edges. -/
def topRailCoords : Fin 18 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (100, 650)
  | ⟨3, _⟩ => (536, 758)
  | ⟨4, _⟩ => (251, 783)
  | ⟨5, _⟩ => (775, 785)
  | ⟨6, _⟩ => (900, 750)
  | ⟨7, _⟩ => (642, 716)
  | ⟨8, _⟩ => (100, 850)
  | ⟨9, _⟩ => (100, 750)
  | ⟨10, _⟩ => (835, 818)
  | ⟨11, _⟩ => (841, 815)
  | ⟨12, _⟩ => (899, 702)
  | ⟨13, _⟩ => (898, 701)
  | ⟨14, _⟩ => (240, 821)
  | ⟨15, _⟩ => (375, 824)
  | ⟨16, _⟩ => (166, 758)
  | ⟨17, _⟩ => (155, 737)
  | _ => (0, 0)
def topRailEdges : List (Fin 18 × Fin 18) := [
  (0, 10), (0, 11), (1, 12), (1, 13), (2, 3), (2, 4), (2, 7), (3, 4),
  (3, 5), (3, 7), (4, 14), (4, 15), (4, 16), (4, 17), (5, 6), (5, 7),
  (5, 10), (5, 11), (6, 7), (6, 12), (6, 13), (8, 14), (8, 15), (9, 16),
  (9, 17), (10, 11), (12, 13), (14, 15), (16, 17)
]
def topRailGraph : SimpleGraph (Fin 18) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topRailEdges ∨ (v, u) ∈ topRailEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topRail_check : PlanarEmbed.checkIntEmbedding topRailEdges topRailCoords = true := by decide
lemma topRail_box : ∀ v : Fin 18, 100 ≤ (topRailCoords v).1 ∧ (topRailCoords v).1 ≤ 900 ∧ 100 ≤ (topRailCoords v).2 ∧ (topRailCoords v).2 ≤ 900 := by decide
lemma topRail_embed : PlanarEmbed.IsStraightLineEmbedding topRailGraph (fun v => PlanarEmbed.intToReal (topRailCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topRailEdges topRailCoords (fun _ _ h => h.2) topRail_check
def topRailProj : Fin 18 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 2)
  | ⟨9, _⟩ => (false, 2)
  | ⟨10, _⟩ => (false, 1)
  | ⟨11, _⟩ => (false, 2)
  | ⟨12, _⟩ => (false, 2)
  | ⟨13, _⟩ => (false, 0)
  | ⟨14, _⟩ => (false, 0)
  | ⟨15, _⟩ => (false, 1)
  | ⟨16, _⟩ => (false, 0)
  | ⟨17, _⟩ => (false, 1)
  | _ => (false, 0)
abbrev topRail_W0 : Fin 18 := ⟨8, by decide⟩
abbrev topRail_W1 : Fin 18 := ⟨9, by decide⟩
abbrev topRail_R00 : Fin 18 := ⟨2, by decide⟩
abbrev topRail_E2 : Fin 18 := ⟨1, by decide⟩
abbrev topRail_R11 : Fin 18 := ⟨6, by decide⟩
abbrev topRail_E0 : Fin 18 := ⟨0, by decide⟩
def topRail_R0 : Fin 3 → Fin 18 | 0 => 2 | 1 => 3 | 2 => 4
def topRail_R1 : Fin 3 → Fin 18 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `topU0Veto`: 33 vertices, 58 edges. -/
def topU0VetoCoords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (704, 593)
  | ⟨3, _⟩ => (528, 452)
  | ⟨4, _⟩ => (617, 524)
  | ⟨5, _⟩ => (680, 467)
  | ⟨6, _⟩ => (707, 467)
  | ⟨7, _⟩ => (710, 515)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (521, 744)
  | ⟨10, _⟩ => (253, 781)
  | ⟨11, _⟩ => (761, 767)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (588, 659)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (500, 100)
  | ⟨18, _⟩ => (708, 458)
  | ⟨19, _⟩ => (732, 447)
  | ⟨20, _⟩ => (710, 457)
  | ⟨21, _⟩ => (830, 812)
  | ⟨22, _⟩ => (831, 810)
  | ⟨23, _⟩ => (899, 698)
  | ⟨24, _⟩ => (897, 700)
  | ⟨25, _⟩ => (244, 815)
  | ⟨26, _⟩ => (376, 826)
  | ⟨27, _⟩ => (166, 755)
  | ⟨28, _⟩ => (153, 735)
  | ⟨29, _⟩ => (826, 419)
  | ⟨30, _⟩ => (837, 469)
  | ⟨31, _⟩ => (612, 328)
  | ⟨32, _⟩ => (687, 307)
  | _ => (0, 0)
def topU0VetoEdges : List (Fin 33 × Fin 33) := [
  (0, 21), (0, 22), (1, 23), (1, 24), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 19),
  (5, 20), (6, 7), (6, 18), (7, 19), (8, 9), (8, 10), (8, 13), (9, 10),
  (9, 11), (9, 13), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13),
  (11, 21), (11, 22), (12, 13), (12, 23), (12, 24), (14, 25), (14, 26), (15, 27),
  (15, 28), (16, 29), (16, 30), (17, 31), (17, 32), (18, 19), (18, 20), (19, 20),
  (19, 29), (19, 30), (19, 31), (19, 32), (21, 22), (23, 24), (25, 26), (27, 28),
  (29, 30), (31, 32)
]
def topU0VetoGraph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topU0VetoEdges ∨ (v, u) ∈ topU0VetoEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topU0Veto_check : PlanarEmbed.checkIntEmbedding topU0VetoEdges topU0VetoCoords = true := by decide
lemma topU0Veto_box : ∀ v : Fin 33, 100 ≤ (topU0VetoCoords v).1 ∧ (topU0VetoCoords v).1 ≤ 900 ∧ 100 ≤ (topU0VetoCoords v).2 ∧ (topU0VetoCoords v).2 ≤ 900 := by decide
lemma topU0Veto_embed : PlanarEmbed.IsStraightLineEmbedding topU0VetoGraph (fun v => PlanarEmbed.intToReal (topU0VetoCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topU0VetoEdges topU0VetoCoords (fun _ _ h => h.2) topU0Veto_check
def topU0VetoProj : Fin 33 → Bool × Fin 3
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
  | ⟨17, _⟩ => (true, 1)
  | ⟨18, _⟩ => (true, 0)
  | ⟨19, _⟩ => (true, 1)
  | ⟨20, _⟩ => (true, 2)
  | ⟨21, _⟩ => (false, 1)
  | ⟨22, _⟩ => (false, 2)
  | ⟨23, _⟩ => (false, 2)
  | ⟨24, _⟩ => (false, 0)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 1)
  | ⟨27, _⟩ => (false, 0)
  | ⟨28, _⟩ => (false, 1)
  | ⟨29, _⟩ => (true, 2)
  | ⟨30, _⟩ => (true, 0)
  | ⟨31, _⟩ => (true, 2)
  | ⟨32, _⟩ => (true, 0)
  | _ => (false, 0)
abbrev topU0Veto_W0 : Fin 33 := ⟨14, by decide⟩
abbrev topU0Veto_W1 : Fin 33 := ⟨15, by decide⟩
abbrev topU0Veto_R00 : Fin 33 := ⟨8, by decide⟩
abbrev topU0Veto_XS : Fin 33 := ⟨17, by decide⟩
abbrev topU0Veto_XE : Fin 33 := ⟨16, by decide⟩
abbrev topU0Veto_E2 : Fin 33 := ⟨1, by decide⟩
abbrev topU0Veto_R11 : Fin 33 := ⟨12, by decide⟩
abbrev topU0Veto_E0 : Fin 33 := ⟨0, by decide⟩
def topU0Veto_R0 : Fin 3 → Fin 33 | 0 => 8 | 1 => 9 | 2 => 10
def topU0Veto_R1 : Fin 3 → Fin 33 | 0 => 11 | 1 => 12 | 2 => 13
def topU0Veto_W : Fin 3 → Fin 33 | 0 => 18 | 1 => 19 | 2 => 20
def topU0Veto_Rf : Fin 3 → Fin 33 | 0 => 5 | 1 => 6 | 2 => 7
abbrev topU0Veto_vetoU : Fin 33 := ⟨5, by decide⟩
abbrev topU0Veto_vetoV : Fin 33 := ⟨19, by decide⟩

/-- Tile `topUFork`: 33 vertices, 57 edges. -/
def topUForkCoords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (561, 615)
  | ⟨3, _⟩ => (265, 525)
  | ⟨4, _⟩ => (415, 569)
  | ⟨5, _⟩ => (261, 465)
  | ⟨6, _⟩ => (238, 440)
  | ⟨7, _⟩ => (389, 509)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (501, 747)
  | ⟨10, _⟩ => (247, 782)
  | ⟨11, _⟩ => (742, 775)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (512, 677)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (500, 100)
  | ⟨18, _⟩ => (197, 422)
  | ⟨19, _⟩ => (100, 350)
  | ⟨20, _⟩ => (204, 440)
  | ⟨21, _⟩ => (821, 813)
  | ⟨22, _⟩ => (822, 812)
  | ⟨23, _⟩ => (899, 700)
  | ⟨24, _⟩ => (897, 702)
  | ⟨25, _⟩ => (241, 819)
  | ⟨26, _⟩ => (372, 824)
  | ⟨27, _⟩ => (165, 754)
  | ⟨28, _⟩ => (156, 733)
  | ⟨29, _⟩ => (537, 374)
  | ⟨30, _⟩ => (608, 432)
  | ⟨31, _⟩ => (358, 234)
  | ⟨32, _⟩ => (462, 258)
  | _ => (0, 0)
def topUForkEdges : List (Fin 33 × Fin 33) := [
  (0, 21), (0, 22), (1, 23), (1, 24), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 20),
  (6, 7), (6, 18), (7, 19), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 21),
  (11, 22), (12, 13), (12, 23), (12, 24), (14, 25), (14, 26), (15, 27), (15, 28),
  (16, 29), (16, 30), (17, 31), (17, 32), (18, 19), (18, 20), (19, 20), (19, 29),
  (19, 30), (19, 31), (19, 32), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30),
  (31, 32)
]
def topUForkGraph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topUForkEdges ∨ (v, u) ∈ topUForkEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topUFork_check : PlanarEmbed.checkIntEmbedding topUForkEdges topUForkCoords = true := by decide
lemma topUFork_box : ∀ v : Fin 33, 100 ≤ (topUForkCoords v).1 ∧ (topUForkCoords v).1 ≤ 900 ∧ 100 ≤ (topUForkCoords v).2 ∧ (topUForkCoords v).2 ≤ 900 := by decide
lemma topUFork_embed : PlanarEmbed.IsStraightLineEmbedding topUForkGraph (fun v => PlanarEmbed.intToReal (topUForkCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topUForkEdges topUForkCoords (fun _ _ h => h.2) topUFork_check
def topUForkProj : Fin 33 → Bool × Fin 3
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
  | ⟨17, _⟩ => (true, 1)
  | ⟨18, _⟩ => (true, 0)
  | ⟨19, _⟩ => (true, 1)
  | ⟨20, _⟩ => (true, 2)
  | ⟨21, _⟩ => (false, 1)
  | ⟨22, _⟩ => (false, 2)
  | ⟨23, _⟩ => (false, 2)
  | ⟨24, _⟩ => (false, 0)
  | ⟨25, _⟩ => (false, 0)
  | ⟨26, _⟩ => (false, 1)
  | ⟨27, _⟩ => (false, 0)
  | ⟨28, _⟩ => (false, 1)
  | ⟨29, _⟩ => (true, 2)
  | ⟨30, _⟩ => (true, 0)
  | ⟨31, _⟩ => (true, 2)
  | ⟨32, _⟩ => (true, 0)
  | _ => (false, 0)
abbrev topUFork_W0 : Fin 33 := ⟨14, by decide⟩
abbrev topUFork_W1 : Fin 33 := ⟨15, by decide⟩
abbrev topUFork_R00 : Fin 33 := ⟨8, by decide⟩
abbrev topUFork_X1 : Fin 33 := ⟨19, by decide⟩
abbrev topUFork_XS : Fin 33 := ⟨17, by decide⟩
abbrev topUFork_XE : Fin 33 := ⟨16, by decide⟩
abbrev topUFork_E2 : Fin 33 := ⟨1, by decide⟩
abbrev topUFork_R11 : Fin 33 := ⟨12, by decide⟩
abbrev topUFork_E0 : Fin 33 := ⟨0, by decide⟩
def topUFork_R0 : Fin 3 → Fin 33 | 0 => 8 | 1 => 9 | 2 => 10
def topUFork_R1 : Fin 3 → Fin 33 | 0 => 11 | 1 => 12 | 2 => 13
def topUFork_W : Fin 3 → Fin 33 | 0 => 18 | 1 => 19 | 2 => 20
def topUFork_Rf : Fin 3 → Fin 33 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `topW2E0`: 27 vertices, 47 edges. -/
def topW2E0Coords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (650, 637)
  | ⟨3, _⟩ => (315, 540)
  | ⟨4, _⟩ => (595, 554)
  | ⟨5, _⟩ => (459, 470)
  | ⟨6, _⟩ => (657, 485)
  | ⟨7, _⟩ => (551, 459)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (504, 750)
  | ⟨10, _⟩ => (250, 781)
  | ⟨11, _⟩ => (749, 776)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (534, 684)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (535, 422)
  | ⟨18, _⟩ => (100, 350)
  | ⟨19, _⟩ => (825, 810)
  | ⟨20, _⟩ => (823, 813)
  | ⟨21, _⟩ => (899, 698)
  | ⟨22, _⟩ => (898, 699)
  | ⟨23, _⟩ => (244, 820)
  | ⟨24, _⟩ => (369, 823)
  | ⟨25, _⟩ => (170, 751)
  | ⟨26, _⟩ => (156, 732)
  | _ => (0, 0)
def topW2E0Edges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 12), (2, 13),
  (3, 4), (3, 5), (3, 13), (4, 5), (4, 6), (5, 6), (5, 7), (5, 18),
  (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13), (11, 19),
  (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25), (15, 26),
  (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topW2E0Graph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW2E0Edges ∨ (v, u) ∈ topW2E0Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW2E0_check : PlanarEmbed.checkIntEmbedding topW2E0Edges topW2E0Coords = true := by decide
lemma topW2E0_box : ∀ v : Fin 27, 100 ≤ (topW2E0Coords v).1 ∧ (topW2E0Coords v).1 ≤ 900 ∧ 100 ≤ (topW2E0Coords v).2 ∧ (topW2E0Coords v).2 ≤ 900 := by decide
lemma topW2E0_embed : PlanarEmbed.IsStraightLineEmbedding topW2E0Graph (fun v => PlanarEmbed.intToReal (topW2E0Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW2E0Edges topW2E0Coords (fun _ _ h => h.2) topW2E0_check
def topW2E0Proj : Fin 27 → Bool × Fin 3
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
abbrev topW2E0_W0 : Fin 27 := ⟨14, by decide⟩
abbrev topW2E0_W1 : Fin 27 := ⟨15, by decide⟩
abbrev topW2E0_R00 : Fin 27 := ⟨8, by decide⟩
abbrev topW2E0_X2 : Fin 27 := ⟨18, by decide⟩
abbrev topW2E0_X0 : Fin 27 := ⟨16, by decide⟩
abbrev topW2E0_E2 : Fin 27 := ⟨1, by decide⟩
abbrev topW2E0_R11 : Fin 27 := ⟨12, by decide⟩
abbrev topW2E0_E0 : Fin 27 := ⟨0, by decide⟩
def topW2E0_R0 : Fin 3 → Fin 27 | 0 => 8 | 1 => 9 | 2 => 10
def topW2E0_R1 : Fin 3 → Fin 27 | 0 => 11 | 1 => 12 | 2 => 13
def topW2E0_W : Fin 3 → Fin 27 | 0 => 16 | 1 => 17 | 2 => 18
def topW2E0_Rf : Fin 3 → Fin 27 | 0 => 5 | 1 => 6 | 2 => 7

/-- Tile `topS2E0`: 27 vertices, 47 edges. -/
def topS2E0Coords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (708, 600)
  | ⟨3, _⟩ => (467, 443)
  | ⟨4, _⟩ => (691, 493)
  | ⟨5, _⟩ => (635, 360)
  | ⟨6, _⟩ => (754, 424)
  | ⟨7, _⟩ => (697, 367)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (514, 744)
  | ⟨10, _⟩ => (251, 780)
  | ⟨11, _⟩ => (758, 770)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (573, 660)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (699, 319)
  | ⟨18, _⟩ => (500, 100)
  | ⟨19, _⟩ => (830, 807)
  | ⟨20, _⟩ => (828, 810)
  | ⟨21, _⟩ => (899, 698)
  | ⟨22, _⟩ => (898, 699)
  | ⟨23, _⟩ => (244, 820)
  | ⟨24, _⟩ => (370, 822)
  | ⟨25, _⟩ => (170, 751)
  | ⟨26, _⟩ => (157, 731)
  | _ => (0, 0)
def topS2E0Edges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 12), (2, 13),
  (3, 4), (3, 5), (3, 13), (4, 5), (4, 6), (5, 6), (5, 7), (5, 18),
  (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13), (11, 19),
  (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25), (15, 26),
  (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topS2E0Graph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topS2E0Edges ∨ (v, u) ∈ topS2E0Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topS2E0_check : PlanarEmbed.checkIntEmbedding topS2E0Edges topS2E0Coords = true := by decide
lemma topS2E0_box : ∀ v : Fin 27, 100 ≤ (topS2E0Coords v).1 ∧ (topS2E0Coords v).1 ≤ 900 ∧ 100 ≤ (topS2E0Coords v).2 ∧ (topS2E0Coords v).2 ≤ 900 := by decide
lemma topS2E0_embed : PlanarEmbed.IsStraightLineEmbedding topS2E0Graph (fun v => PlanarEmbed.intToReal (topS2E0Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topS2E0Edges topS2E0Coords (fun _ _ h => h.2) topS2E0_check
def topS2E0Proj : Fin 27 → Bool × Fin 3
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
abbrev topS2E0_W0 : Fin 27 := ⟨14, by decide⟩
abbrev topS2E0_W1 : Fin 27 := ⟨15, by decide⟩
abbrev topS2E0_R00 : Fin 27 := ⟨8, by decide⟩
abbrev topS2E0_X2 : Fin 27 := ⟨18, by decide⟩
abbrev topS2E0_X0 : Fin 27 := ⟨16, by decide⟩
abbrev topS2E0_E2 : Fin 27 := ⟨1, by decide⟩
abbrev topS2E0_R11 : Fin 27 := ⟨12, by decide⟩
abbrev topS2E0_E0 : Fin 27 := ⟨0, by decide⟩
def topS2E0_R0 : Fin 3 → Fin 27 | 0 => 8 | 1 => 9 | 2 => 10
def topS2E0_R1 : Fin 3 → Fin 27 | 0 => 11 | 1 => 12 | 2 => 13
def topS2E0_W : Fin 3 → Fin 27 | 0 => 16 | 1 => 17 | 2 => 18
def topS2E0_Rf : Fin 3 → Fin 27 | 0 => 5 | 1 => 6 | 2 => 7

end PlanarExpTiles
end FracDenom
