/-
Arbitrary downward closed predicates at every point of a block of
folds. All settings agree outside the block and on the real cube.
-/
import FracDenom.DiagramFinite

namespace FracDenom.Diagram

variable {J : Type} {m K : ℕ} (P : Finset J → Data m → Prop)

def middleTest (K : ℕ) (T : Finset J) (p : Data m) :=
  p = 0 ∨ (K ≤ p.1 ∧ P T p)

theorem independent (K : ℕ)
    (h : ∀ ⦃T U⦄, T ⊆ U → ∀ p, Fits p → K ≤ p.1 → p.1 < 2*K → P U p → P T p) :
    Table (middleTest P K) (2*K) := by
  refine ⟨fun _ => Or.inl rfl,?_,?_⟩
  · rintro T p q _ _ (rfl|⟨hp,ep⟩) (rfl|⟨hq,eq⟩) hl
    · exact Or.inl (zero_add _)
    · rw [zero_add]; exact Or.inr ⟨hq,eq⟩
    · rw [add_zero]; exact Or.inr ⟨hp,ep⟩
    · omega
  · rintro T U hh p hp hl (e|⟨hk,ep⟩)
    · exact Or.inl e
    · exact Or.inr ⟨hk,h hh p hp hk hl ep⟩

variable [Fintype J]

theorem block (hk : 0 < K)
    (h : ∀ ⦃T U⦄, T ⊆ U → ∀ p, Fits p → K ≤ p.1 → p.1 < 2*K → P U p → P T p) :
    ∃ M : Family J m, Attainable M (2*K) ∧
      (∀ T, convexHull ℝ (slopes (M T)) = Set.Icc 0 1) ∧
      ∀ T s, 0 < s → ∀ z, (∀ i, z i ≤ s) →
        ((s,z) ∈ M T ↔ 2*K ≤ s ∨ (K ≤ s ∧ P T (s,z))) := by
  let q := independent P K h
  have hl : 0 < 2*K := by omega
  refine ⟨_,q.realize hl,q.cube hl,fun T s hs z hz => ?_⟩
  have hn : (s,z) ≠ (0 : Data m) := fun he => hs.ne' (congrArg Prod.fst he)
  have hf : Fits (s,z) := hz
  rw [q.coe]
  simp only [middleTest,hf,true_and,hn,false_or]
  by_cases he : s < 2*K
  · simp [he,he.not_ge]
  · simp [he,le_of_not_gt he]

end FracDenom.Diagram
