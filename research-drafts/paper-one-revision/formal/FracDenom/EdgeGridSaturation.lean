/-
Every name in a saturated cell occurs in the original list.
-/
import FracDenom.EdgeGridReduce

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]
variable {d : V} {u₁ u₂ : Ω} {i : Ω → I}
variable [Fintype Ω] {F : I → Finset V → Finset Ω}
variable {α β : ℕ} {l : Ω → Option (V ⊕ I)}

variable {D : Finset Ω}

theorem Reduced.saturate (p : Reduced t F l α β h P R M T) (k : e.card = 2)
    (g : ∀ o ∈ M, e ∈ T o r → o ∈ D) (w : (∑ x ∈ e, P x) + R r + D.card ≤ h) :
    F r e = provision l r e D := by
  apply eq_of_subset_of_card_le (p.sub k g)
  rw [p.array.lists r e k]
  exact (p.provided k r D).trans (by have := p.cost; omega)

theorem Reduced.forced (p : Reduced t F l α β h P R M T) (n : x ≠ y)
    (g : ∀ o ∈ M, {x,y} ∈ T o r → o ∈ D) (w : P x + P y + R r + D.card ≤ h)
    (q : l o = some (.inl x) ∨ l o = some (.inl y) ∨ l o = some (.inr r) ∨ o ∈ D) :
    o ∈ F r {x,y} := by
  rw [p.saturate (card_pair n) g (by rw [sum_pair n]; exact w)]
  simpa [provision,mem_tags,or_assoc] using q

def Across (P : V → ℕ) (x y : V) := x ∈ zeros P ∧ y ∉ zeros P

omit [Fintype I] [Fintype Ω] in
theorem Across.ne (g : Across P x y) : x ≠ y := by
  rintro rfl
  exact g.2 g.1

omit [Fintype I] [Fintype Ω] in
theorem Across.sum (g : Across P x y) (h : ∀ z, P z ≤ 1) : P x + P y ≤ 1 := by
  rw [mem_zeros.mp g.1,zero_add]
  exact h y

theorem Reduced.one_cross (p : Reduced t F l α β 1 P R M T) (k : One P R M T)
    (g : Across P x y)
    (q : l o = some (.inl x) ∨ l o = some (.inl y) ∨ l o = some (.inr r)) :
    o ∈ F r {x,y} := by
  refine p.forced (D:=∅) g.ne ?_ ?_ (by tauto)
  · intro u hu z
    rw [k.triangle u hu r] at z
    exact (g.2 ((mem_powersetCard.mp z).1 (by simp))).elim
  rw [card_empty,k.none]
  simpa using g.sum k.small

theorem Reduced.twins_cross (p : Reduced t F l α β 2 P R M T) (k : Twins P R M T a b i)
    (g : Across P x y)
    (q : l o = some (.inl x) ∨ l o = some (.inl y) ∨ l o = some (.inr r) ∨ o ∈ group M i r) :
    o ∈ F r {x,y} := by
  refine p.forced g.ne ?_ ?_ q
  · intro u hu z
    refine mem_filter.mpr ⟨hu,?_⟩
    by_contra d
    have he := (k.balls u hu z).2 (Ne.symm d)
    exact g.2 (by rw [k.zero,← he]; simp)
  have := k.assign r
  have := g.sum k.small
  omega

end FracDenom.EdgeGrid
