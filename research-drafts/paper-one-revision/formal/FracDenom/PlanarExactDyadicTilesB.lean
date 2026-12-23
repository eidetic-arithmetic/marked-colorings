/-
Two certified planar two-prism tiles (`topZcC` for 4-column DISJ and `topV2Zv` for 4-column COVER)
for `PlanarExactDyadicEmbed.lean` (`Proposition~\ref{planar-exact-dyadic}`).
-/
import FracDenom.PlanarEmbed

set_option linter.unusedSectionVars false

namespace FracDenom
namespace PlanarExactDyadicTiles

/-- Two-prism tile `topZcC`: 42 vertices, 76 edges. -/
def topZcCCoords : Fin 42 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (599, 551)
  | ⟨3, _⟩ => (447, 532)
  | ⟨4, _⟩ => (473, 484)
  | ⟨5, _⟩ => (384, 475)
  | ⟨6, _⟩ => (421, 457)
  | ⟨7, _⟩ => (377, 439)
  | ⟨8, _⟩ => (342, 410)
  | ⟨9, _⟩ => (288, 425)
  | ⟨10, _⟩ => (284, 399)
  | ⟨11, _⟩ => (561, 443)
  | ⟨12, _⟩ => (537, 462)
  | ⟨13, _⟩ => (598, 464)
  | ⟨14, _⟩ => (900, 350)
  | ⟨15, _⟩ => (500, 100)
  | ⟨16, _⟩ => (100, 650)
  | ⟨17, _⟩ => (375, 715)
  | ⟨18, _⟩ => (214, 749)
  | ⟨19, _⟩ => (634, 753)
  | ⟨20, _⟩ => (900, 750)
  | ⟨21, _⟩ => (479, 637)
  | ⟨22, _⟩ => (100, 850)
  | ⟨23, _⟩ => (100, 750)
  | ⟨24, _⟩ => (100, 350)
  | ⟨25, _⟩ => (254, 381)
  | ⟨26, _⟩ => (346, 376)
  | ⟨27, _⟩ => (530, 426)
  | ⟨28, _⟩ => (566, 378)
  | ⟨29, _⟩ => (555, 423)
  | ⟨30, _⟩ => (754, 797)
  | ⟨31, _⟩ => (684, 797)
  | ⟨32, _⟩ => (861, 652)
  | ⟨33, _⟩ => (887, 684)
  | ⟨34, _⟩ => (712, 354)
  | ⟨35, _⟩ => (734, 402)
  | ⟨36, _⟩ => (555, 256)
  | ⟨37, _⟩ => (506, 257)
  | ⟨38, _⟩ => (234, 795)
  | ⟨39, _⟩ => (174, 794)
  | ⟨40, _⟩ => (154, 756)
  | ⟨41, _⟩ => (152, 745)
  | _ => (0, 0)
def topZcCEdges : List (Fin 42 × Fin 42) := [
  (0, 30), (0, 31), (1, 32), (1, 33), (2, 3), (2, 4), (2, 12), (2, 13),
  (2, 20), (2, 21), (3, 4), (3, 5), (3, 21), (4, 5), (4, 6), (4, 12),
  (5, 6), (5, 7), (5, 9), (6, 7), (7, 8), (7, 9), (8, 9), (8, 10),
  (8, 26), (9, 10), (9, 24), (10, 25), (11, 12), (11, 13), (11, 29), (12, 13),
  (12, 27), (13, 28), (14, 34), (14, 35), (15, 36), (15, 37), (16, 17), (16, 18),
  (16, 21), (17, 18), (17, 19), (17, 21), (18, 38), (18, 39), (18, 40), (18, 41),
  (19, 20), (19, 21), (19, 30), (19, 31), (20, 21), (20, 32), (20, 33), (22, 38),
  (22, 39), (23, 40), (23, 41), (24, 25), (24, 26), (25, 26), (26, 28), (27, 28),
  (27, 29), (28, 29), (28, 34), (28, 35), (28, 36), (28, 37), (30, 31), (32, 33),
  (34, 35), (36, 37), (38, 39), (40, 41)
]
def topZcCGraph : SimpleGraph (Fin 42) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topZcCEdges ∨ (v, u) ∈ topZcCEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topZcC_check : PlanarEmbed.checkIntEmbedding topZcCEdges topZcCCoords = true := by decide
lemma topZcC_box : ∀ v : Fin 42, 100 ≤ (topZcCCoords v).1 ∧ (topZcCCoords v).1 ≤ 900 ∧ 100 ≤ (topZcCCoords v).2 ∧ (topZcCCoords v).2 ≤ 900 := by decide
lemma topZcC_embed : PlanarEmbed.IsStraightLineEmbedding topZcCGraph (fun v => PlanarEmbed.intToReal (topZcCCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topZcCEdges topZcCCoords (fun _ _ h => h.2) topZcC_check
def topZcCProj : Fin 42 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 0)
  | ⟨3, _⟩ => (0, 1)
  | ⟨4, _⟩ => (0, 2)
  | ⟨5, _⟩ => (0, 0)
  | ⟨6, _⟩ => (0, 1)
  | ⟨7, _⟩ => (0, 2)
  | ⟨8, _⟩ => (0, 0)
  | ⟨9, _⟩ => (0, 1)
  | ⟨10, _⟩ => (0, 2)
  | ⟨11, _⟩ => (0, 0)
  | ⟨12, _⟩ => (0, 1)
  | ⟨13, _⟩ => (0, 2)
  | ⟨14, _⟩ => (2, 1)
  | ⟨15, _⟩ => (2, 1)
  | ⟨16, _⟩ => (0, 0)
  | ⟨17, _⟩ => (0, 1)
  | ⟨18, _⟩ => (0, 2)
  | ⟨19, _⟩ => (0, 0)
  | ⟨20, _⟩ => (0, 1)
  | ⟨21, _⟩ => (0, 2)
  | ⟨22, _⟩ => (0, 2)
  | ⟨23, _⟩ => (0, 2)
  | ⟨24, _⟩ => (1, 0)
  | ⟨25, _⟩ => (1, 1)
  | ⟨26, _⟩ => (1, 2)
  | ⟨27, _⟩ => (2, 0)
  | ⟨28, _⟩ => (2, 1)
  | ⟨29, _⟩ => (2, 2)
  | ⟨30, _⟩ => (0, 1)
  | ⟨31, _⟩ => (0, 2)
  | ⟨32, _⟩ => (0, 2)
  | ⟨33, _⟩ => (0, 0)
  | ⟨34, _⟩ => (2, 2)
  | ⟨35, _⟩ => (2, 0)
  | ⟨36, _⟩ => (2, 2)
  | ⟨37, _⟩ => (2, 0)
  | ⟨38, _⟩ => (0, 0)
  | ⟨39, _⟩ => (0, 1)
  | ⟨40, _⟩ => (0, 0)
  | ⟨41, _⟩ => (0, 1)
  | _ => (0, 0)
def topZcC_R0 : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨16, by decide⟩
  | ⟨1, _⟩ => ⟨17, by decide⟩
  | ⟨2, _⟩ => ⟨18, by decide⟩
def topZcC_R1 : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨19, by decide⟩
  | ⟨1, _⟩ => ⟨20, by decide⟩
  | ⟨2, _⟩ => ⟨21, by decide⟩
def topZcC_L0 : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
def topZcC_L1 : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩
def topZcC_RfX : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨8, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨10, by decide⟩
def topZcC_RfY : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨11, by decide⟩
  | ⟨1, _⟩ => ⟨12, by decide⟩
  | ⟨2, _⟩ => ⟨13, by decide⟩
def topZcC_WX : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨24, by decide⟩
  | ⟨1, _⟩ => ⟨25, by decide⟩
  | ⟨2, _⟩ => ⟨26, by decide⟩
def topZcC_WY : Fin 3 → Fin 42
  | ⟨0, _⟩ => ⟨27, by decide⟩
  | ⟨1, _⟩ => ⟨28, by decide⟩
  | ⟨2, _⟩ => ⟨29, by decide⟩
def topZcC_W0 : Fin 42 := ⟨22, by decide⟩
def topZcC_W1 : Fin 42 := ⟨23, by decide⟩
def topZcC_W2 : Fin 42 := ⟨16, by decide⟩
def topZcC_E0 : Fin 42 := ⟨0, by decide⟩
def topZcC_E1 : Fin 42 := ⟨20, by decide⟩
def topZcC_E2 : Fin 42 := ⟨1, by decide⟩
def topZcC_PW : Fin 42 := ⟨24, by decide⟩
def topZcC_PS : Fin 42 := ⟨15, by decide⟩
def topZcC_PE : Fin 42 := ⟨14, by decide⟩

/-- Two-prism tile `topV2Zv`: 33 vertices, 60 edges. -/
def topV2ZvCoords : Fin 33 → ℤ × ℤ
  | ⟨0, _⟩ => (900, 850)
  | ⟨1, _⟩ => (900, 650)
  | ⟨2, _⟩ => (717, 514)
  | ⟨3, _⟩ => (581, 407)
  | ⟨4, _⟩ => (664, 369)
  | ⟨5, _⟩ => (580, 287)
  | ⟨6, _⟩ => (547, 240)
  | ⟨7, _⟩ => (531, 274)
  | ⟨8, _⟩ => (712, 334)
  | ⟨9, _⟩ => (772, 405)
  | ⟨10, _⟩ => (763, 352)
  | ⟨11, _⟩ => (100, 650)
  | ⟨12, _⟩ => (393, 704)
  | ⟨13, _⟩ => (219, 747)
  | ⟨14, _⟩ => (649, 743)
  | ⟨15, _⟩ => (900, 750)
  | ⟨16, _⟩ => (542, 596)
  | ⟨17, _⟩ => (100, 850)
  | ⟨18, _⟩ => (100, 750)
  | ⟨19, _⟩ => (538, 199)
  | ⟨20, _⟩ => (500, 100)
  | ⟨21, _⟩ => (559, 217)
  | ⟨22, _⟩ => (900, 350)
  | ⟨23, _⟩ => (784, 335)
  | ⟨24, _⟩ => (710, 285)
  | ⟨25, _⟩ => (761, 792)
  | ⟨26, _⟩ => (691, 792)
  | ⟨27, _⟩ => (885, 660)
  | ⟨28, _⟩ => (895, 687)
  | ⟨29, _⟩ => (238, 793)
  | ⟨30, _⟩ => (177, 792)
  | ⟨31, _⟩ => (156, 755)
  | ⟨32, _⟩ => (154, 744)
  | _ => (0, 0)
def topV2ZvEdges : List (Fin 33 × Fin 33) := [
  (0, 25), (0, 26), (1, 27), (1, 28), (2, 3), (2, 4), (2, 9), (2, 15),
  (2, 16), (3, 4), (3, 5), (3, 7), (3, 16), (4, 5), (4, 8), (4, 9),
  (5, 6), (5, 7), (5, 21), (6, 7), (6, 19), (7, 20), (8, 9), (8, 10),
  (8, 24), (9, 10), (9, 22), (10, 23), (11, 12), (11, 13), (11, 16), (12, 13),
  (12, 14), (12, 16), (13, 29), (13, 30), (13, 31), (13, 32), (14, 15), (14, 16),
  (14, 25), (14, 26), (15, 16), (15, 27), (15, 28), (17, 29), (17, 30), (18, 31),
  (18, 32), (19, 20), (19, 21), (20, 21), (20, 24), (22, 23), (22, 24), (23, 24),
  (25, 26), (27, 28), (29, 30), (31, 32)
]
def topV2ZvGraph : SimpleGraph (Fin 33) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ topV2ZvEdges ∨ (v, u) ∈ topV2ZvEdges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
lemma topV2Zv_check : PlanarEmbed.checkIntEmbedding topV2ZvEdges topV2ZvCoords = true := by decide
lemma topV2Zv_box : ∀ v : Fin 33, 100 ≤ (topV2ZvCoords v).1 ∧ (topV2ZvCoords v).1 ≤ 900 ∧ 100 ≤ (topV2ZvCoords v).2 ∧ (topV2ZvCoords v).2 ≤ 900 := by decide
lemma topV2Zv_embed : PlanarEmbed.IsStraightLineEmbedding topV2ZvGraph (fun v => PlanarEmbed.intToReal (topV2ZvCoords v)) :=
  PlanarEmbed.isStraightLineEmbedding_of_intCheck topV2ZvEdges topV2ZvCoords (fun _ _ h => h.2) topV2Zv_check
def topV2ZvProj : Fin 33 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (0, 0)
  | ⟨3, _⟩ => (0, 1)
  | ⟨4, _⟩ => (0, 2)
  | ⟨5, _⟩ => (0, 0)
  | ⟨6, _⟩ => (0, 1)
  | ⟨7, _⟩ => (0, 2)
  | ⟨8, _⟩ => (0, 0)
  | ⟨9, _⟩ => (0, 1)
  | ⟨10, _⟩ => (0, 2)
  | ⟨11, _⟩ => (0, 0)
  | ⟨12, _⟩ => (0, 1)
  | ⟨13, _⟩ => (0, 2)
  | ⟨14, _⟩ => (0, 0)
  | ⟨15, _⟩ => (0, 1)
  | ⟨16, _⟩ => (0, 2)
  | ⟨17, _⟩ => (0, 2)
  | ⟨18, _⟩ => (0, 2)
  | ⟨19, _⟩ => (1, 0)
  | ⟨20, _⟩ => (1, 1)
  | ⟨21, _⟩ => (1, 2)
  | ⟨22, _⟩ => (2, 0)
  | ⟨23, _⟩ => (2, 1)
  | ⟨24, _⟩ => (2, 2)
  | ⟨25, _⟩ => (0, 1)
  | ⟨26, _⟩ => (0, 2)
  | ⟨27, _⟩ => (0, 2)
  | ⟨28, _⟩ => (0, 0)
  | ⟨29, _⟩ => (0, 0)
  | ⟨30, _⟩ => (0, 1)
  | ⟨31, _⟩ => (0, 0)
  | ⟨32, _⟩ => (0, 1)
  | _ => (0, 0)
def topV2Zv_R0 : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨11, by decide⟩
  | ⟨1, _⟩ => ⟨12, by decide⟩
  | ⟨2, _⟩ => ⟨13, by decide⟩
def topV2Zv_R1 : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨14, by decide⟩
  | ⟨1, _⟩ => ⟨15, by decide⟩
  | ⟨2, _⟩ => ⟨16, by decide⟩
def topV2Zv_L0 : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
def topV2Zv_L1 : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩
def topV2Zv_RfX : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨5, by decide⟩
  | ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩
def topV2Zv_RfY : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨8, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨10, by decide⟩
def topV2Zv_WX : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨19, by decide⟩
  | ⟨1, _⟩ => ⟨20, by decide⟩
  | ⟨2, _⟩ => ⟨21, by decide⟩
def topV2Zv_WY : Fin 3 → Fin 33
  | ⟨0, _⟩ => ⟨22, by decide⟩
  | ⟨1, _⟩ => ⟨23, by decide⟩
  | ⟨2, _⟩ => ⟨24, by decide⟩
def topV2Zv_W0 : Fin 33 := ⟨17, by decide⟩
def topV2Zv_W1 : Fin 33 := ⟨18, by decide⟩
def topV2Zv_W2 : Fin 33 := ⟨11, by decide⟩
def topV2Zv_E0 : Fin 33 := ⟨0, by decide⟩
def topV2Zv_E1 : Fin 33 := ⟨15, by decide⟩
def topV2Zv_E2 : Fin 33 := ⟨1, by decide⟩
def topV2Zv_PS : Fin 33 := ⟨20, by decide⟩
def topV2Zv_PE : Fin 33 := ⟨22, by decide⟩

end PlanarExactDyadicTiles
end FracDenom
