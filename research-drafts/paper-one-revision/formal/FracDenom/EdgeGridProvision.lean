/-
Reconstructing cell covers from marked and unmarked occurrences.
-/
import FracDenom.EdgeGridArray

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

structure Charge (F : I → Finset V → Finset Ω) (l : Ω → Option (V ⊕ I))
    (α β : ℕ) (P : V → ℕ) (R : I → ℕ) (M : Finset Ω) (T : Ω → I → Finset (Finset V)) : Prop where
  point : ∀ x, (tags l (some (.inl x))).card = α + P x
  line : ∀ r, (tags l (some (.inr r))).card = β + R r
  no : tags l none = M
  seen : ∀ o, Marks F o (l o)
  support : T = trace F

noncomputable def provision (l : Ω → Option (V ⊕ I)) (r : I) (e : Finset V) (D : Finset Ω) :=
  (e.biUnion (fun x => tags l (some (.inl x)))) ∪ tags l (some (.inr r)) ∪ D

variable {D : Finset Ω}

omit [Fintype I] in
theorem Charge.see (p : Charge F l α β P R M T) (k : e.card = 2) (m : o ∈ F r e) :
    (∃ x ∈ e, l o = some (.inl x)) ∨ l o = some (.inr r) ∨ (o ∈ M ∧ e ∈ T o r) := by
  have i := p.seen o
  have j := mem_trace.mpr (show e.card = 2 ∧ o ∈ F r e from ⟨k,m⟩)
  cases h : l o with
  | none =>
    rw [← p.no,p.support]
    exact .inr (.inr ⟨mem_tags.mpr h,j⟩)
  | some u =>
    rw [h] at i
    cases u with
    | inl x => exact .inl ⟨x,i r j,rfl⟩
    | inr s => exact .inr (.inl (by rw [i r ⟨e,j⟩]))

omit [Fintype I] in
theorem Charge.sub (p : Charge F l α β P R M T) (k : e.card = 2)
    (g : ∀ o ∈ M, e ∈ T o r → o ∈ D) : F r e ⊆ provision l r e D := by
  intro o ho
  rcases p.see k ho with ⟨x,hx,u⟩|u|⟨a,b⟩
  · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_tags.mpr u⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_tags.mpr u))
  exact mem_union_right _ (g o a b)

omit [Fintype I] in
theorem Charge.provided (p : Charge F l α β P R M T) (k : e.card = 2) (r : I) (D : Finset Ω) :
    (provision l r e D).card ≤ 2*α+β+(∑ b ∈ e, P b)+R r+D.card := by
  have g := card_biUnion_le (s:=e) (t:=fun x => tags l (some (.inl x)))
  simp only [p.point,sum_add_distrib,sum_const,smul_eq_mul,k] at g
  unfold provision
  refine (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) _)
  rw [p.line]
  omega

theorem Charge.total (p : Charge F l α β P R M T) :
    Fintype.card V*α + (∑ x, P x) + (Fintype.card I*β + ∑ r, R r) + M.card =
      Fintype.card Ω := by
  have h := tag_total l
  simpa only [p.point,p.line,p.no,sum_add_distrib,sum_const,smul_eq_mul,card_univ] using h

end FracDenom.EdgeGrid
