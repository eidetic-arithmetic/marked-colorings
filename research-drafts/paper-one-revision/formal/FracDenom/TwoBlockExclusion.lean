/-
Reordering the lighter block to exclude every repetition on an extra column.
-/
import FracDenom.TwoBlockPeak

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}

omit [Fintype V] [Fintype Ω] in
theorem rearrange (h : 3 ≤ Fintype.card I) (g : Split A C) (n : a ≠ b) :
    ∃ σ : Equiv.Perm I, Separate (diag (A ∘ σ) C) a b := by
  by_cases z : Separate (diag A C) a b
  · exact ⟨Equiv.refl _,z⟩
  unfold Separate at z
  push Not at z
  obtain ⟨i,l,r⟩ := z
  obtain ⟨j,u,_⟩ := Witness.third h i i
  refine ⟨Equiv.swap i j,?_⟩
  intro k p q
  have y := eq_edge (g.matching.card i) l r n
  have v := eq_edge (show (diag (A ∘ Equiv.swap i j) C k).card = 2 from
    card_pair (g.gap _ _)) p q n
  have f : C i ∈ diag (A ∘ Equiv.swap i j) C k := by rw [v,← y]; simp [diag]
  have e : i = k := g.right (mem_singleton.mp ((mem_insert.mp f).resolve_left
    (g.symm.gap i _)))
  subst k
  have w : A i ∈ diag (A ∘ Equiv.swap i j) C i := by rw [v,← y]; simp [diag]
  simp only [diag,mem_insert,Function.comp_apply,Equiv.swap_apply_left,mem_singleton] at w
  exact w.elim (g.left.ne u.symm) (g.gap i i)

theorem exclusion (p : EdgeGrid.Array t F) (g : Split A C) (h : value F A C < value F C A) :
    ∃ σ : Equiv.Perm I, Sealed F (diag (A ∘ σ) C) := by
  cases unequal p g h with
  | majority _ _ _ _ _ _ _ k => exact ⟨Equiv.refl _,k g.matching⟩
  | pair _ _ n _ k =>
    obtain ⟨σ,l⟩ := rearrange p.size g n
    exact ⟨σ,k (g.permute σ (Equiv.refl _)).matching l⟩
  | corner _ _ _ _ n _ _ _ k =>
    obtain ⟨σ,l⟩ := rearrange p.size g n
    exact ⟨σ,k (g.permute σ (Equiv.refl _)).matching l⟩

end FracDenom.TwoBlock
