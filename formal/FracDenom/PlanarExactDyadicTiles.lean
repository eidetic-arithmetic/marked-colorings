/-
Certified planar two-rail tiles for `PlanarExactDyadicEmbed.lean` (`Proposition~\ref{planar-exact-dyadic}`).
Every tile fits in `[100, 900]^2` (pitch `M = 1000`, margin `B = 100`) and is kernel-certified
straight-line planar in `ℝ²` via `PlanarEmbed.checkIntEmbedding`.
-/
import FracDenom.PlanarEmbed

set_option linter.unusedSectionVars false

namespace FracDenom
namespace PlanarExactDyadicTiles

/-- Tile `topW0E2`: 27 vertices, 47 edges. -/
def topW0E2Coords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (592, 600)
  | ⟨3, _⟩ => (621, 581)
  | ⟨4, _⟩ => (674, 579)
  | ⟨5, _⟩ => (688, 477)
  | ⟨6, _⟩ => (499, 499)
  | ⟨7, _⟩ => (563, 442)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (380, 726)
  | ⟨10, _⟩ => (215, 752)
  | ⟨11, _⟩ => (638, 762)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (494, 674)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (100, 350)
  | ⟨17, _⟩ => (531, 396)
  | ⟨18, _⟩ => (900, 350)
  | ⟨19, _⟩ => (756, 801)
  | ⟨20, _⟩ => (686, 801)
  | ⟨21, _⟩ => (893, 689)
  | ⟨22, _⟩ => (879, 667)
  | ⟨23, _⟩ => (235, 797)
  | ⟨24, _⟩ => (175, 795)
  | ⟨25, _⟩ => (154, 757)
  | ⟨26, _⟩ => (153, 746)
  | _ => (0, 0)
def topW0E2Edges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 6), (2, 12),
  (2, 13), (3, 4), (4, 5), (4, 6), (4, 12), (5, 6), (5, 7), (5, 18),
  (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13), (11, 19),
  (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25), (15, 26),
  (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topW0E2Graph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW0E2Edges ∨ (v, u) ∈ topW0E2Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW0E2_check : PlanarEmbed.checkIntEmbedding topW0E2Edges topW0E2Coords = true := by decide
lemma topW0E2_box : ∀ v : Fin 27, 100 ≤ (topW0E2Coords v).1 ∧ (topW0E2Coords v).1 ≤ 900 ∧ 100 ≤ (topW0E2Coords v).2 ∧ (topW0E2Coords v).2 ≤ 900 := by decide
lemma topW0E2_embed : PlanarEmbed.IsStraightLineEmbedding topW0E2Graph (fun v => PlanarEmbed.intToReal (topW0E2Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW0E2Edges topW0E2Coords (fun _ _ h => h.2) topW0E2_check
def topW0E2Proj : Fin 27 → Bool × Fin 3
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
def topW0E2_R0 : Fin 3 → Fin 27
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topW0E2_R1 : Fin 3 → Fin 27
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topW0E2_L0 : Fin 3 → Fin 27
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topW0E2_L1 : Fin 3 → Fin 27
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topW0E2_Rf : Fin 3 → Fin 27 := topW0E2_L1
def topW0E2_W : Fin 3 → Fin 27
  | 0 => ⟨16, by decide⟩ | 1 => ⟨17, by decide⟩ | 2 => ⟨18, by decide⟩
def topW0E2_W0 : Fin 27 := ⟨14, by decide⟩
def topW0E2_W1 : Fin 27 := ⟨15, by decide⟩
def topW0E2_W2 : Fin 27 := ⟨8, by decide⟩
def topW0E2_E0 : Fin 27 := ⟨0, by decide⟩
def topW0E2_E1 : Fin 27 := ⟨12, by decide⟩
def topW0E2_E2 : Fin 27 := ⟨1, by decide⟩
def topW0E2_PW : Fin 27 := ⟨16, by decide⟩
def topW0E2_PE : Fin 27 := ⟨18, by decide⟩

/-- Tile `topS0E2`: 27 vertices, 47 edges. -/
def topS0E2Coords : Fin 27 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (678, 546)
  | ⟨3, _⟩ => (710, 525)
  | ⟨4, _⟩ => (753, 530)
  | ⟨5, _⟩ => (774, 424)
  | ⟨6, _⟩ => (657, 400)
  | ⟨7, _⟩ => (710, 350)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (391, 718)
  | ⟨10, _⟩ => (218, 750)
  | ⟨11, _⟩ => (648, 756)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (535, 648)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (500, 100)
  | ⟨17, _⟩ => (705, 287)
  | ⟨18, _⟩ => (900, 350)
  | ⟨19, _⟩ => (760, 798)
  | ⟨20, _⟩ => (691, 798)
  | ⟨21, _⟩ => (896, 687)
  | ⟨22, _⟩ => (887, 662)
  | ⟨23, _⟩ => (237, 796)
  | ⟨24, _⟩ => (176, 794)
  | ⟨25, _⟩ => (156, 756)
  | ⟨26, _⟩ => (154, 745)
  | _ => (0, 0)
def topS0E2Edges : List (Fin 27 × Fin 27) := [
  (0, 19), (0, 20), (1, 21), (1, 22), (2, 3), (2, 4), (2, 6), (2, 12),
  (2, 13), (3, 4), (4, 5), (4, 6), (4, 12), (5, 6), (5, 7), (5, 18),
  (6, 7), (6, 16), (7, 17), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 23), (10, 24), (10, 25), (10, 26), (11, 12), (11, 13), (11, 19),
  (11, 20), (12, 13), (12, 21), (12, 22), (14, 23), (14, 24), (15, 25), (15, 26),
  (16, 17), (16, 18), (17, 18), (19, 20), (21, 22), (23, 24), (25, 26)
]
def topS0E2Graph : SimpleGraph (Fin 27) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topS0E2Edges ∨ (v, u) ∈ topS0E2Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topS0E2_check : PlanarEmbed.checkIntEmbedding topS0E2Edges topS0E2Coords = true := by decide
lemma topS0E2_box : ∀ v : Fin 27, 100 ≤ (topS0E2Coords v).1 ∧ (topS0E2Coords v).1 ≤ 900 ∧ 100 ≤ (topS0E2Coords v).2 ∧ (topS0E2Coords v).2 ≤ 900 := by decide
lemma topS0E2_embed : PlanarEmbed.IsStraightLineEmbedding topS0E2Graph (fun v => PlanarEmbed.intToReal (topS0E2Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topS0E2Edges topS0E2Coords (fun _ _ h => h.2) topS0E2_check
def topS0E2Proj : Fin 27 → Bool × Fin 3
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
def topS0E2_R0 : Fin 3 → Fin 27
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topS0E2_R1 : Fin 3 → Fin 27
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topS0E2_L0 : Fin 3 → Fin 27
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topS0E2_L1 : Fin 3 → Fin 27
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topS0E2_Rf : Fin 3 → Fin 27 := topS0E2_L1
def topS0E2_W : Fin 3 → Fin 27
  | 0 => ⟨16, by decide⟩ | 1 => ⟨17, by decide⟩ | 2 => ⟨18, by decide⟩
def topS0E2_W0 : Fin 27 := ⟨14, by decide⟩
def topS0E2_W1 : Fin 27 := ⟨15, by decide⟩
def topS0E2_W2 : Fin 27 := ⟨8, by decide⟩
def topS0E2_E0 : Fin 27 := ⟨0, by decide⟩
def topS0E2_E1 : Fin 27 := ⟨12, by decide⟩
def topS0E2_E2 : Fin 27 := ⟨1, by decide⟩
def topS0E2_PS : Fin 27 := ⟨16, by decide⟩
def topS0E2_PE : Fin 27 := ⟨18, by decide⟩

/-- Tile `topShW1S2E2`: 33 vertices, 57 edges. -/
def topShW1S2E2Coords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (577, 580)
  | ⟨3, _⟩ => (450, 570)
  | ⟨4, _⟩ => (429, 519)
  | ⟨5, _⟩ => (328, 448)
  | ⟨6, _⟩ => (477, 465)
  | ⟨7, _⟩ => (368, 421)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (375, 719)
  | ⟨10, _⟩ => (214, 750)
  | ⟨11, _⟩ => (634, 756)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (479, 651)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (500, 100)
  | ⟨18, _⟩ => (333, 387)
  | ⟨19, _⟩ => (100, 350)
  | ⟨20, _⟩ => (495, 354)
  | ⟨21, _⟩ => (754, 798)
  | ⟨22, _⟩ => (684, 798)
  | ⟨23, _⟩ => (884, 684)
  | ⟨24, _⟩ => (852, 652)
  | ⟨25, _⟩ => (234, 796)
  | ⟨26, _⟩ => (174, 794)
  | ⟨27, _⟩ => (154, 756)
  | ⟨28, _⟩ => (152, 745)
  | ⟨29, _⟩ => (700, 393)
  | ⟨30, _⟩ => (678, 344)
  | ⟨31, _⟩ => (478, 239)
  | ⟨32, _⟩ => (523, 243)
  | _ => (0, 0)
def topShW1S2E2Edges : List (Fin 33 × Fin 33) := [
  (0, 21), (0, 22), (1, 23), (1, 24), (2, 3), (2, 4), (2, 6), (2, 12),
  (2, 13), (3, 4), (3, 13), (4, 5), (4, 6), (5, 6), (5, 7), (5, 19),
  (6, 7), (6, 20), (7, 18), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 21),
  (11, 22), (12, 13), (12, 23), (12, 24), (14, 25), (14, 26), (15, 27), (15, 28),
  (16, 29), (16, 30), (17, 31), (17, 32), (18, 19), (18, 20), (19, 20), (20, 29),
  (20, 30), (20, 31), (20, 32), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30),
  (31, 32)
]
def topShW1S2E2Graph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topShW1S2E2Edges ∨ (v, u) ∈ topShW1S2E2Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topShW1S2E2_check : PlanarEmbed.checkIntEmbedding topShW1S2E2Edges topShW1S2E2Coords = true := by decide
lemma topShW1S2E2_box : ∀ v : Fin 33, 100 ≤ (topShW1S2E2Coords v).1 ∧ (topShW1S2E2Coords v).1 ≤ 900 ∧ 100 ≤ (topShW1S2E2Coords v).2 ∧ (topShW1S2E2Coords v).2 ≤ 900 := by decide
lemma topShW1S2E2_embed : PlanarEmbed.IsStraightLineEmbedding topShW1S2E2Graph (fun v => PlanarEmbed.intToReal (topShW1S2E2Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topShW1S2E2Edges topShW1S2E2Coords (fun _ _ h => h.2) topShW1S2E2_check
def topShW1S2E2Proj : Fin 33 → Bool × Fin 3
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
  | ⟨16, _⟩ => (true, 2)
  | ⟨17, _⟩ => (true, 2)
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
  | ⟨29, _⟩ => (true, 0)
  | ⟨30, _⟩ => (true, 1)
  | ⟨31, _⟩ => (true, 0)
  | ⟨32, _⟩ => (true, 1)
  | _ => (false, 0)
def topShW1S2E2_R0 : Fin 3 → Fin 33
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topShW1S2E2_R1 : Fin 3 → Fin 33
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topShW1S2E2_L0 : Fin 3 → Fin 33
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topShW1S2E2_L1 : Fin 3 → Fin 33
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topShW1S2E2_Rf : Fin 3 → Fin 33 := topShW1S2E2_L1
def topShW1S2E2_W : Fin 3 → Fin 33
  | 0 => ⟨18, by decide⟩ | 1 => ⟨19, by decide⟩ | 2 => ⟨20, by decide⟩
def topShW1S2E2_W0 : Fin 33 := ⟨14, by decide⟩
def topShW1S2E2_W1 : Fin 33 := ⟨15, by decide⟩
def topShW1S2E2_W2 : Fin 33 := ⟨8, by decide⟩
def topShW1S2E2_E0 : Fin 33 := ⟨0, by decide⟩
def topShW1S2E2_E1 : Fin 33 := ⟨12, by decide⟩
def topShW1S2E2_E2 : Fin 33 := ⟨1, by decide⟩
def topShW1S2E2_PW : Fin 33 := ⟨19, by decide⟩
def topShW1S2E2_PS : Fin 33 := ⟨17, by decide⟩
def topShW1S2E2_PE : Fin 33 := ⟨16, by decide⟩

/-- Tile `topW1S1E1`: 36 vertices, 62 edges. -/
def topW1S1E1Coords : Fin 36 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (640, 584)
  | ⟨3, _⟩ => (546, 546)
  | ⟨4, _⟩ => (592, 559)
  | ⟨5, _⟩ => (511, 491)
  | ⟨6, _⟩ => (536, 475)
  | ⟨7, _⟩ => (582, 504)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (386, 717)
  | ⟨10, _⟩ => (217, 750)
  | ⟨11, _⟩ => (643, 754)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (515, 642)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (500, 100)
  | ⟨18, _⟩ => (100, 350)
  | ⟨19, _⟩ => (525, 451)
  | ⟨20, _⟩ => (532, 397)
  | ⟨21, _⟩ => (496, 460)
  | ⟨22, _⟩ => (758, 797)
  | ⟨23, _⟩ => (688, 797)
  | ⟨24, _⟩ => (887, 685)
  | ⟨25, _⟩ => (860, 656)
  | ⟨26, _⟩ => (236, 795)
  | ⟨27, _⟩ => (176, 794)
  | ⟨28, _⟩ => (155, 756)
  | ⟨29, _⟩ => (154, 745)
  | ⟨30, _⟩ => (721, 412)
  | ⟨31, _⟩ => (697, 363)
  | ⟨32, _⟩ => (491, 264)
  | ⟨33, _⟩ => (539, 264)
  | ⟨34, _⟩ => (342, 360)
  | ⟨35, _⟩ => (342, 400)
  | _ => (0, 0)
def topW1S1E1Edges : List (Fin 36 × Fin 36) := [
  (0, 22), (0, 23), (1, 24), (1, 25), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 21),
  (6, 7), (6, 19), (7, 20), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 26), (10, 27), (10, 28), (10, 29), (11, 12), (11, 13), (11, 22),
  (11, 23), (12, 13), (12, 24), (12, 25), (14, 26), (14, 27), (15, 28), (15, 29),
  (16, 30), (16, 31), (17, 32), (17, 33), (18, 34), (18, 35), (19, 20), (19, 21),
  (20, 21), (20, 30), (20, 31), (20, 32), (20, 33), (20, 34), (20, 35), (22, 23),
  (24, 25), (26, 27), (28, 29), (30, 31), (32, 33), (34, 35)
]
def topW1S1E1Graph : SimpleGraph (Fin 36) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW1S1E1Edges ∨ (v, u) ∈ topW1S1E1Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW1S1E1_check : PlanarEmbed.checkIntEmbedding topW1S1E1Edges topW1S1E1Coords = true := by decide
lemma topW1S1E1_box : ∀ v : Fin 36, 100 ≤ (topW1S1E1Coords v).1 ∧ (topW1S1E1Coords v).1 ≤ 900 ∧ 100 ≤ (topW1S1E1Coords v).2 ∧ (topW1S1E1Coords v).2 ≤ 900 := by decide
lemma topW1S1E1_embed : PlanarEmbed.IsStraightLineEmbedding topW1S1E1Graph (fun v => PlanarEmbed.intToReal (topW1S1E1Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW1S1E1Edges topW1S1E1Coords (fun _ _ h => h.2) topW1S1E1_check
def topW1S1E1Proj : Fin 36 → Bool × Fin 3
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
  | ⟨18, _⟩ => (true, 1)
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
  | ⟨30, _⟩ => (true, 2)
  | ⟨31, _⟩ => (true, 0)
  | ⟨32, _⟩ => (true, 2)
  | ⟨33, _⟩ => (true, 0)
  | ⟨34, _⟩ => (true, 2)
  | ⟨35, _⟩ => (true, 0)
  | _ => (false, 0)
def topW1S1E1_R0 : Fin 3 → Fin 36
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topW1S1E1_R1 : Fin 3 → Fin 36
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topW1S1E1_L0 : Fin 3 → Fin 36
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topW1S1E1_L1 : Fin 3 → Fin 36
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topW1S1E1_Rf : Fin 3 → Fin 36 := topW1S1E1_L1
def topW1S1E1_W : Fin 3 → Fin 36
  | 0 => ⟨19, by decide⟩ | 1 => ⟨20, by decide⟩ | 2 => ⟨21, by decide⟩
def topW1S1E1_W0 : Fin 36 := ⟨14, by decide⟩
def topW1S1E1_W1 : Fin 36 := ⟨15, by decide⟩
def topW1S1E1_W2 : Fin 36 := ⟨8, by decide⟩
def topW1S1E1_E0 : Fin 36 := ⟨0, by decide⟩
def topW1S1E1_E1 : Fin 36 := ⟨12, by decide⟩
def topW1S1E1_E2 : Fin 36 := ⟨1, by decide⟩
def topW1S1E1_PW : Fin 36 := ⟨18, by decide⟩
def topW1S1E1_PS : Fin 36 := ⟨17, by decide⟩
def topW1S1E1_PE : Fin 36 := ⟨16, by decide⟩

/-- Tile `topW0S0E1`: 33 vertices, 57 edges. -/
def topW0S0E1Coords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (675, 563)
  | ⟨3, _⟩ => (546, 550)
  | ⟨4, _⟩ => (563, 514)
  | ⟨5, _⟩ => (695, 422)
  | ⟨6, _⟩ => (613, 456)
  | ⟨7, _⟩ => (747, 462)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (388, 716)
  | ⟨10, _⟩ => (217, 750)
  | ⟨11, _⟩ => (645, 753)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (525, 638)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (500, 100)
  | ⟨17, _⟩ => (100, 350)
  | ⟨18, _⟩ => (551, 346)
  | ⟨19, _⟩ => (900, 350)
  | ⟨20, _⟩ => (710, 385)
  | ⟨21, _⟩ => (759, 797)
  | ⟨22, _⟩ => (690, 797)
  | ⟨23, _⟩ => (894, 688)
  | ⟨24, _⟩ => (882, 665)
  | ⟨25, _⟩ => (237, 795)
  | ⟨26, _⟩ => (176, 794)
  | ⟨27, _⟩ => (155, 756)
  | ⟨28, _⟩ => (154, 745)
  | ⟨29, _⟩ => (498, 239)
  | ⟨30, _⟩ => (543, 236)
  | ⟨31, _⟩ => (352, 337)
  | ⟨32, _⟩ => (355, 380)
  | _ => (0, 0)
def topW0S0E1Edges : List (Fin 33 × Fin 33) := [
  (0, 21), (0, 22), (1, 23), (1, 24), (2, 3), (2, 4), (2, 6), (2, 7),
  (2, 12), (2, 13), (3, 4), (3, 13), (4, 6), (5, 6), (5, 7), (5, 20),
  (6, 7), (6, 18), (7, 19), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 21),
  (11, 22), (12, 13), (12, 23), (12, 24), (14, 25), (14, 26), (15, 27), (15, 28),
  (16, 29), (16, 30), (17, 31), (17, 32), (18, 19), (18, 20), (18, 29), (18, 30),
  (18, 31), (18, 32), (19, 20), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30),
  (31, 32)
]
def topW0S0E1Graph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW0S0E1Edges ∨ (v, u) ∈ topW0S0E1Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW0S0E1_check : PlanarEmbed.checkIntEmbedding topW0S0E1Edges topW0S0E1Coords = true := by decide
lemma topW0S0E1_box : ∀ v : Fin 33, 100 ≤ (topW0S0E1Coords v).1 ∧ (topW0S0E1Coords v).1 ≤ 900 ∧ 100 ≤ (topW0S0E1Coords v).2 ∧ (topW0S0E1Coords v).2 ≤ 900 := by decide
lemma topW0S0E1_embed : PlanarEmbed.IsStraightLineEmbedding topW0S0E1Graph (fun v => PlanarEmbed.intToReal (topW0S0E1Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW0S0E1Edges topW0S0E1Coords (fun _ _ h => h.2) topW0S0E1_check
def topW0S0E1Proj : Fin 33 → Bool × Fin 3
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
  | ⟨17, _⟩ => (true, 0)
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
  | ⟨29, _⟩ => (true, 1)
  | ⟨30, _⟩ => (true, 2)
  | ⟨31, _⟩ => (true, 1)
  | ⟨32, _⟩ => (true, 2)
  | _ => (false, 0)
def topW0S0E1_R0 : Fin 3 → Fin 33
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topW0S0E1_R1 : Fin 3 → Fin 33
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topW0S0E1_L0 : Fin 3 → Fin 33
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topW0S0E1_L1 : Fin 3 → Fin 33
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topW0S0E1_Rf : Fin 3 → Fin 33 := topW0S0E1_L1
def topW0S0E1_W : Fin 3 → Fin 33
  | 0 => ⟨18, by decide⟩ | 1 => ⟨19, by decide⟩ | 2 => ⟨20, by decide⟩
def topW0S0E1_W0 : Fin 33 := ⟨14, by decide⟩
def topW0S0E1_W1 : Fin 33 := ⟨15, by decide⟩
def topW0S0E1_W2 : Fin 33 := ⟨8, by decide⟩
def topW0S0E1_E0 : Fin 33 := ⟨0, by decide⟩
def topW0S0E1_E1 : Fin 33 := ⟨12, by decide⟩
def topW0S0E1_E2 : Fin 33 := ⟨1, by decide⟩
def topW0S0E1_PW : Fin 33 := ⟨17, by decide⟩
def topW0S0E1_PS : Fin 33 := ⟨16, by decide⟩
def topW0S0E1_PE : Fin 33 := ⟨19, by decide⟩

/-- Tile `topW1E1`: 33 vertices, 57 edges. -/
def topW1E1Coords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (643, 613)
  | ⟨3, _⟩ => (550, 583)
  | ⟨4, _⟩ => (596, 594)
  | ⟨5, _⟩ => (518, 542)
  | ⟨6, _⟩ => (542, 534)
  | ⟨7, _⟩ => (587, 555)
  | ⟨8, _⟩ => (100, 650)
  | ⟨9, _⟩ => (386, 721)
  | ⟨10, _⟩ => (217, 751)
  | ⟨11, _⟩ => (643, 758)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (517, 658)
  | ⟨14, _⟩ => (100, 850)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (900, 350)
  | ⟨17, _⟩ => (100, 350)
  | ⟨18, _⟩ => (533, 520)
  | ⟨19, _⟩ => (542, 489)
  | ⟨20, _⟩ => (503, 522)
  | ⟨21, _⟩ => (758, 799)
  | ⟨22, _⟩ => (689, 799)
  | ⟨23, _⟩ => (887, 688)
  | ⟨24, _⟩ => (861, 663)
  | ⟨25, _⟩ => (236, 796)
  | ⟨26, _⟩ => (176, 794)
  | ⟨27, _⟩ => (155, 757)
  | ⟨28, _⟩ => (154, 745)
  | ⟨29, _⟩ => (717, 458)
  | ⟨30, _⟩ => (669, 426)
  | ⟨31, _⟩ => (379, 424)
  | ⟨32, _⟩ => (355, 448)
  | _ => (0, 0)
def topW1E1Edges : List (Fin 33 × Fin 33) := [
  (0, 21), (0, 22), (1, 23), (1, 24), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 20),
  (6, 7), (6, 18), (7, 19), (8, 9), (8, 10), (8, 13), (9, 10), (9, 11),
  (9, 13), (10, 25), (10, 26), (10, 27), (10, 28), (11, 12), (11, 13), (11, 21),
  (11, 22), (12, 13), (12, 23), (12, 24), (14, 25), (14, 26), (15, 27), (15, 28),
  (16, 29), (16, 30), (17, 31), (17, 32), (18, 19), (18, 20), (19, 20), (19, 29),
  (19, 30), (19, 31), (19, 32), (21, 22), (23, 24), (25, 26), (27, 28), (29, 30),
  (31, 32)
]
def topW1E1Graph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topW1E1Edges ∨ (v, u) ∈ topW1E1Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topW1E1_check : PlanarEmbed.checkIntEmbedding topW1E1Edges topW1E1Coords = true := by decide
lemma topW1E1_box : ∀ v : Fin 33, 100 ≤ (topW1E1Coords v).1 ∧ (topW1E1Coords v).1 ≤ 900 ∧ 100 ≤ (topW1E1Coords v).2 ∧ (topW1E1Coords v).2 ≤ 900 := by decide
lemma topW1E1_embed : PlanarEmbed.IsStraightLineEmbedding topW1E1Graph (fun v => PlanarEmbed.intToReal (topW1E1Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topW1E1Edges topW1E1Coords (fun _ _ h => h.2) topW1E1_check
def topW1E1Proj : Fin 33 → Bool × Fin 3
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
def topW1E1_R0 : Fin 3 → Fin 33
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def topW1E1_R1 : Fin 3 → Fin 33
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def topW1E1_L0 : Fin 3 → Fin 33
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def topW1E1_L1 : Fin 3 → Fin 33
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def topW1E1_Rf : Fin 3 → Fin 33 := topW1E1_L1
def topW1E1_W : Fin 3 → Fin 33
  | 0 => ⟨18, by decide⟩ | 1 => ⟨19, by decide⟩ | 2 => ⟨20, by decide⟩
def topW1E1_W0 : Fin 33 := ⟨14, by decide⟩
def topW1E1_W1 : Fin 33 := ⟨15, by decide⟩
def topW1E1_W2 : Fin 33 := ⟨8, by decide⟩
def topW1E1_E0 : Fin 33 := ⟨0, by decide⟩
def topW1E1_E1 : Fin 33 := ⟨12, by decide⟩
def topW1E1_E2 : Fin 33 := ⟨1, by decide⟩
def topW1E1_PW : Fin 33 := ⟨17, by decide⟩
def topW1E1_PE : Fin 33 := ⟨16, by decide⟩

/-- Tile `dyadTopU0`: 36 vertices, 64 edges. -/
def dyadTopU0Coords : Fin 36 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (654, 636)
  | ⟨3, _⟩ => (554, 618)
  | ⟨4, _⟩ => (603, 623)
  | ⟨5, _⟩ => (520, 572)
  | ⟨6, _⟩ => (549, 564)
  | ⟨7, _⟩ => (591, 582)
  | ⟨8, _⟩ => (422, 694)
  | ⟨9, _⟩ => (451, 731)
  | ⟨10, _⟩ => (427, 713)
  | ⟨11, _⟩ => (671, 766)
  | ⟨12, _⟩ => (900, 750)
  | ⟨13, _⟩ => (570, 687)
  | ⟨14, _⟩ => (289, 771)
  | ⟨15, _⟩ => (100, 750)
  | ⟨16, _⟩ => (335, 711)
  | ⟨17, _⟩ => (100, 850)
  | ⟨18, _⟩ => (100, 650)
  | ⟨19, _⟩ => (900, 350)
  | ⟨20, _⟩ => (100, 350)
  | ⟨21, _⟩ => (542, 550)
  | ⟨22, _⟩ => (537, 522)
  | ⟨23, _⟩ => (534, 551)
  | ⟨24, _⟩ => (772, 803)
  | ⟨25, _⟩ => (707, 804)
  | ⟨26, _⟩ => (887, 689)
  | ⟨27, _⟩ => (861, 667)
  | ⟨28, _⟩ => (208, 805)
  | ⟨29, _⟩ => (270, 806)
  | ⟨30, _⟩ => (166, 675)
  | ⟨31, _⟩ => (122, 692)
  | ⟨32, _⟩ => (715, 473)
  | ⟨33, _⟩ => (667, 441)
  | ⟨34, _⟩ => (337, 481)
  | ⟨35, _⟩ => (373, 444)
  | _ => (0, 0)
def dyadTopU0Edges : List (Fin 36 × Fin 36) := [
  (0, 24), (0, 25), (1, 26), (1, 27), (2, 3), (2, 4), (2, 7), (2, 12),
  (2, 13), (3, 4), (3, 5), (3, 7), (3, 13), (5, 6), (5, 7), (5, 22),
  (5, 23), (6, 7), (6, 21), (7, 22), (8, 9), (8, 10), (8, 13), (8, 16),
  (9, 10), (9, 11), (9, 13), (9, 14), (9, 16), (11, 12), (11, 13), (11, 24),
  (11, 25), (12, 13), (12, 26), (12, 27), (14, 15), (14, 16), (14, 28), (14, 29),
  (15, 16), (15, 30), (15, 31), (17, 28), (17, 29), (18, 30), (18, 31), (19, 32),
  (19, 33), (20, 34), (20, 35), (21, 22), (21, 23), (22, 23), (22, 32), (22, 33),
  (22, 34), (22, 35), (24, 25), (26, 27), (28, 29), (30, 31), (32, 33), (34, 35)
]
def dyadTopU0Graph : SimpleGraph (Fin 36) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ dyadTopU0Edges ∨ (v, u) ∈ dyadTopU0Edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma dyadTopU0_check : PlanarEmbed.checkIntEmbedding dyadTopU0Edges dyadTopU0Coords = true := by decide
lemma dyadTopU0_box : ∀ v : Fin 36, 100 ≤ (dyadTopU0Coords v).1 ∧ (dyadTopU0Coords v).1 ≤ 900 ∧ 100 ≤ (dyadTopU0Coords v).2 ∧ (dyadTopU0Coords v).2 ≤ 900 := by decide
lemma dyadTopU0_embed : PlanarEmbed.IsStraightLineEmbedding dyadTopU0Graph (fun v => PlanarEmbed.intToReal (dyadTopU0Coords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck dyadTopU0Edges dyadTopU0Coords (fun _ _ h => h.2) dyadTopU0_check
def dyadTopU0Proj : Fin 36 → Bool × Fin 3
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
  | ⟨17, _⟩ => (false, 0)
  | ⟨18, _⟩ => (false, 1)
  | ⟨19, _⟩ => (true, 1)
  | ⟨20, _⟩ => (true, 1)
  | ⟨21, _⟩ => (true, 0)
  | ⟨22, _⟩ => (true, 1)
  | ⟨23, _⟩ => (true, 2)
  | ⟨24, _⟩ => (false, 1)
  | ⟨25, _⟩ => (false, 2)
  | ⟨26, _⟩ => (false, 2)
  | ⟨27, _⟩ => (false, 0)
  | ⟨28, _⟩ => (false, 1)
  | ⟨29, _⟩ => (false, 2)
  | ⟨30, _⟩ => (false, 2)
  | ⟨31, _⟩ => (false, 0)
  | ⟨32, _⟩ => (true, 2)
  | ⟨33, _⟩ => (true, 0)
  | ⟨34, _⟩ => (true, 2)
  | ⟨35, _⟩ => (true, 0)
  | _ => (false, 0)
def dyadTopU0_R0 : Fin 3 → Fin 36
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def dyadTopU0_R1 : Fin 3 → Fin 36
  | 0 => ⟨11, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨13, by decide⟩
def dyadTopU0_RL : Fin 3 → Fin 36
  | 0 => ⟨14, by decide⟩ | 1 => ⟨15, by decide⟩ | 2 => ⟨16, by decide⟩
def dyadTopU0_L0 : Fin 3 → Fin 36
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def dyadTopU0_L1 : Fin 3 → Fin 36
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def dyadTopU0_Rf : Fin 3 → Fin 36 := dyadTopU0_L1
def dyadTopU0_W : Fin 3 → Fin 36
  | 0 => ⟨21, by decide⟩ | 1 => ⟨22, by decide⟩ | 2 => ⟨23, by decide⟩
def dyadTopU0_WL0 : Fin 36 := ⟨17, by decide⟩
def dyadTopU0_WL1 : Fin 36 := ⟨15, by decide⟩
def dyadTopU0_WL2 : Fin 36 := ⟨18, by decide⟩
def dyadTopU0_E0 : Fin 36 := ⟨0, by decide⟩
def dyadTopU0_E1 : Fin 36 := ⟨12, by decide⟩
def dyadTopU0_E2 : Fin 36 := ⟨1, by decide⟩
def dyadTopU0_PW : Fin 36 := ⟨20, by decide⟩
def dyadTopU0_PE : Fin 36 := ⟨19, by decide⟩
def dyadTopU0_vetoU : Fin 36 := ⟨5, by decide⟩
def dyadTopU0_vetoV : Fin 36 := ⟨22, by decide⟩

/-- Tile `dyadBotCenter`: 21 vertices, 35 edges. -/
def dyadBotCenterCoords : Fin 21 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (492, 757)
  | ⟨3, _⟩ => (493, 774)
  | ⟨4, _⟩ => (483, 765)
  | ⟨5, _⟩ => (689, 790)
  | ⟨6, _⟩ => (900, 750)
  | ⟨7, _⟩ => (615, 758)
  | ⟨8, _⟩ => (310, 790)
  | ⟨9, _⟩ => (100, 750)
  | ⟨10, _⟩ => (393, 759)
  | ⟨11, _⟩ => (100, 850)
  | ⟨12, _⟩ => (100, 650)
  | ⟨13, _⟩ => (781, 814)
  | ⟨14, _⟩ => (717, 817)
  | ⟨15, _⟩ => (864, 702)
  | ⟨16, _⟩ => (791, 706)
  | ⟨17, _⟩ => (218, 814)
  | ⟨18, _⟩ => (282, 817)
  | ⟨19, _⟩ => (209, 706)
  | ⟨20, _⟩ => (136, 702)
  | _ => (0, 0)
def dyadBotCenterEdges : List (Fin 21 × Fin 21) := [
  (0, 13), (0, 14), (1, 15), (1, 16), (2, 3), (2, 4), (2, 7), (2, 10),
  (3, 4), (3, 5), (3, 7), (3, 8), (3, 10), (5, 6), (5, 7), (5, 13),
  (5, 14), (6, 7), (6, 15), (6, 16), (8, 9), (8, 10), (8, 17), (8, 18),
  (9, 10), (9, 19), (9, 20), (11, 17), (11, 18), (12, 19), (12, 20), (13, 14),
  (15, 16), (17, 18), (19, 20)
]
def dyadBotCenterGraph : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ dyadBotCenterEdges ∨ (v, u) ∈ dyadBotCenterEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma dyadBotCenter_check : PlanarEmbed.checkIntEmbedding dyadBotCenterEdges dyadBotCenterCoords = true := by decide
lemma dyadBotCenter_box : ∀ v : Fin 21, 100 ≤ (dyadBotCenterCoords v).1 ∧ (dyadBotCenterCoords v).1 ≤ 900 ∧ 100 ≤ (dyadBotCenterCoords v).2 ∧ (dyadBotCenterCoords v).2 ≤ 900 := by decide
lemma dyadBotCenter_embed : PlanarEmbed.IsStraightLineEmbedding dyadBotCenterGraph (fun v => PlanarEmbed.intToReal (dyadBotCenterCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck dyadBotCenterEdges dyadBotCenterCoords (fun _ _ h => h.2) dyadBotCenter_check
def dyadBotCenterProj : Fin 21 → Bool × Fin 3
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
  | ⟨13, _⟩ => (false, 1)
  | ⟨14, _⟩ => (false, 2)
  | ⟨15, _⟩ => (false, 2)
  | ⟨16, _⟩ => (false, 0)
  | ⟨17, _⟩ => (false, 1)
  | ⟨18, _⟩ => (false, 2)
  | ⟨19, _⟩ => (false, 2)
  | ⟨20, _⟩ => (false, 0)
  | _ => (false, 0)
def dyadBotCenter_R0 : Fin 3 → Fin 21
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def dyadBotCenter_R1 : Fin 3 → Fin 21
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def dyadBotCenter_RL : Fin 3 → Fin 21
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def dyadBotCenter_WL0 : Fin 21 := ⟨11, by decide⟩
def dyadBotCenter_WL1 : Fin 21 := ⟨9, by decide⟩
def dyadBotCenter_WL2 : Fin 21 := ⟨12, by decide⟩
def dyadBotCenter_E0 : Fin 21 := ⟨0, by decide⟩
def dyadBotCenter_E1 : Fin 21 := ⟨6, by decide⟩
def dyadBotCenter_E2 : Fin 21 := ⟨1, by decide⟩

/-- Tile `dyadTopLink`: 18 vertices, 29 edges. -/
def dyadTopLinkCoords : Fin 18 → ℤ × ℤ
  | ⟨0, _⟩ => (100, 650)
  | ⟨1, _⟩ => (268, 487)
  | ⟨2, _⟩ => (172, 650)
  | ⟨3, _⟩ => (419, 298)
  | ⟨4, _⟩ => (500, 100)
  | ⟨5, _⟩ => (324, 361)
  | ⟨6, _⟩ => (650, 100)
  | ⟨7, _⟩ => (350, 100)
  | ⟨8, _⟩ => (100, 850)
  | ⟨9, _⟩ => (100, 750)
  | ⟨10, _⟩ => (517, 212)
  | ⟨11, _⟩ => (478, 271)
  | ⟨12, _⟩ => (400, 147)
  | ⟨13, _⟩ => (417, 116)
  | ⟨14, _⟩ => (147, 728)
  | ⟨15, _⟩ => (186, 676)
  | ⟨16, _⟩ => (134, 709)
  | ⟨17, _⟩ => (133, 699)
  | _ => (0, 0)
def dyadTopLinkEdges : List (Fin 18 × Fin 18) := [
  (0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 5), (2, 14), (2, 15),
  (2, 16), (2, 17), (3, 4), (3, 5), (3, 10), (3, 11), (4, 5), (4, 12),
  (4, 13), (6, 10), (6, 11), (7, 12), (7, 13), (8, 14), (8, 15), (9, 16),
  (9, 17), (10, 11), (12, 13), (14, 15), (16, 17)
]
def dyadTopLinkGraph : SimpleGraph (Fin 18) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ dyadTopLinkEdges ∨ (v, u) ∈ dyadTopLinkEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma dyadTopLink_check : PlanarEmbed.checkIntEmbedding dyadTopLinkEdges dyadTopLinkCoords = true := by decide
lemma dyadTopLink_box : ∀ v : Fin 18, 100 ≤ (dyadTopLinkCoords v).1 ∧ (dyadTopLinkCoords v).1 ≤ 900 ∧ 100 ≤ (dyadTopLinkCoords v).2 ∧ (dyadTopLinkCoords v).2 ≤ 900 := by decide
lemma dyadTopLink_embed : PlanarEmbed.IsStraightLineEmbedding dyadTopLinkGraph (fun v => PlanarEmbed.intToReal (dyadTopLinkCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck dyadTopLinkEdges dyadTopLinkCoords (fun _ _ h => h.2) dyadTopLink_check
def dyadTopLinkProj : Fin 18 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 0)
  | ⟨1, _⟩ => (false, 1)
  | ⟨2, _⟩ => (false, 2)
  | ⟨3, _⟩ => (false, 0)
  | ⟨4, _⟩ => (false, 1)
  | ⟨5, _⟩ => (false, 2)
  | ⟨6, _⟩ => (false, 0)
  | ⟨7, _⟩ => (false, 1)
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
def dyadTopLink_R0 : Fin 3 → Fin 18
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩
def dyadTopLink_R1 : Fin 3 → Fin 18
  | 0 => ⟨3, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨5, by decide⟩
def dyadTopLink_W0 : Fin 18 := ⟨8, by decide⟩
def dyadTopLink_W1 : Fin 18 := ⟨9, by decide⟩
def dyadTopLink_W2 : Fin 18 := ⟨0, by decide⟩
def dyadTopLink_S2 : Fin 18 := ⟨7, by decide⟩
def dyadTopLink_S1 : Fin 18 := ⟨4, by decide⟩
def dyadTopLink_S0 : Fin 18 := ⟨6, by decide⟩

/-- Tile `dyadBotLink`: 21 vertices, 35 edges. -/
def dyadBotLinkCoords : Fin 21 → ℤ × ℤ
  | ⟨0, _⟩ => (500, 900)
  | ⟨1, _⟩ => (650, 900)
  | ⟨2, _⟩ => (100, 350)
  | ⟨3, _⟩ => (221, 486)
  | ⟨4, _⟩ => (162, 351)
  | ⟨5, _⟩ => (350, 900)
  | ⟨6, _⟩ => (370, 831)
  | ⟨7, _⟩ => (401, 785)
  | ⟨8, _⟩ => (297, 620)
  | ⟨9, _⟩ => (316, 718)
  | ⟨10, _⟩ => (237, 561)
  | ⟨11, _⟩ => (100, 150)
  | ⟨12, _⟩ => (100, 250)
  | ⟨13, _⟩ => (463, 846)
  | ⟨14, _⟩ => (447, 847)
  | ⟨15, _⟩ => (505, 825)
  | ⟨16, _⟩ => (466, 765)
  | ⟨17, _⟩ => (178, 331)
  | ⟨18, _⟩ => (142, 274)
  | ⟨19, _⟩ => (129, 291)
  | ⟨20, _⟩ => (128, 301)
  | _ => (0, 0)
def dyadBotLinkEdges : List (Fin 21 × Fin 21) := [
  (0, 13), (0, 14), (1, 15), (1, 16), (2, 3), (2, 4), (2, 10), (3, 4),
  (3, 8), (3, 10), (4, 17), (4, 18), (4, 19), (4, 20), (5, 6), (5, 7),
  (5, 9), (6, 7), (7, 8), (7, 9), (7, 13), (7, 14), (7, 15), (7, 16),
  (8, 9), (8, 10), (9, 10), (11, 17), (11, 18), (12, 19), (12, 20), (13, 14),
  (15, 16), (17, 18), (19, 20)
]
def dyadBotLinkGraph : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ dyadBotLinkEdges ∨ (v, u) ∈ dyadBotLinkEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma dyadBotLink_check : PlanarEmbed.checkIntEmbedding dyadBotLinkEdges dyadBotLinkCoords = true := by decide
lemma dyadBotLink_box : ∀ v : Fin 21, 100 ≤ (dyadBotLinkCoords v).1 ∧ (dyadBotLinkCoords v).1 ≤ 900 ∧ 100 ≤ (dyadBotLinkCoords v).2 ∧ (dyadBotLinkCoords v).2 ≤ 900 := by decide
lemma dyadBotLink_embed : PlanarEmbed.IsStraightLineEmbedding dyadBotLinkGraph (fun v => PlanarEmbed.intToReal (dyadBotLinkCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck dyadBotLinkEdges dyadBotLinkCoords (fun _ _ h => h.2) dyadBotLink_check
def dyadBotLinkProj : Fin 21 → Bool × Fin 3
  | ⟨0, _⟩ => (false, 2)
  | ⟨1, _⟩ => (false, 2)
  | ⟨2, _⟩ => (false, 0)
  | ⟨3, _⟩ => (false, 1)
  | ⟨4, _⟩ => (false, 2)
  | ⟨5, _⟩ => (false, 0)
  | ⟨6, _⟩ => (false, 1)
  | ⟨7, _⟩ => (false, 2)
  | ⟨8, _⟩ => (false, 0)
  | ⟨9, _⟩ => (false, 1)
  | ⟨10, _⟩ => (false, 2)
  | ⟨11, _⟩ => (false, 2)
  | ⟨12, _⟩ => (false, 2)
  | ⟨13, _⟩ => (false, 0)
  | ⟨14, _⟩ => (false, 1)
  | ⟨15, _⟩ => (false, 0)
  | ⟨16, _⟩ => (false, 1)
  | ⟨17, _⟩ => (false, 0)
  | ⟨18, _⟩ => (false, 1)
  | ⟨19, _⟩ => (false, 0)
  | ⟨20, _⟩ => (false, 1)
  | _ => (false, 0)
def dyadBotLink_R0 : Fin 3 → Fin 21
  | 0 => ⟨2, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨4, by decide⟩
def dyadBotLink_R1 : Fin 3 → Fin 21
  | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨7, by decide⟩
def dyadBotLink_Rm : Fin 3 → Fin 21
  | 0 => ⟨8, by decide⟩ | 1 => ⟨9, by decide⟩ | 2 => ⟨10, by decide⟩
def dyadBotLink_W0 : Fin 21 := ⟨11, by decide⟩
def dyadBotLink_W1 : Fin 21 := ⟨12, by decide⟩
def dyadBotLink_W2 : Fin 21 := ⟨2, by decide⟩
def dyadBotLink_N0 : Fin 21 := ⟨5, by decide⟩
def dyadBotLink_N1 : Fin 21 := ⟨0, by decide⟩
def dyadBotLink_N2 : Fin 21 := ⟨1, by decide⟩

end PlanarExactDyadicTiles
end FracDenom
