/-
Two independent orders cannot give the same nonconstant test at two unfixed rows.
-/
import FracDenom.SwitchRowsSensitive

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}

variable {D J : Equiv.Perm I → Finset I}

theorem depends (h : ∀ σ τ : Equiv.Perm I, ∀ i, i ≠ o →
      (σ i ∉ D τ ↔ τ i ∉ J σ)) (k : i ≠ o) (q : σ i = τ i) :
    D σ = D τ := by
  ext x
  let u := Equiv.swap i x
  have v := h u σ i k
  have w := h u τ i k
  rw [q] at v
  have a := (v.trans w.symm).not
  simpa [u] using a

variable [Fintype I]

theorem independent (c : 3 ≤ Fintype.card I)
    (h : ∀ σ τ : Equiv.Perm I, ∀ i, i ≠ o → (σ i ∉ D τ ↔ τ i ∉ J σ))
    (σ τ : Equiv.Perm I) : D σ = D τ := by
  obtain ⟨i,j,n,g,k⟩ := two_away c o
  obtain ⟨z,f,l⟩ := Witness.third c (σ i) (τ i)
  obtain ⟨u,a,b⟩ := arrange n f.symm
  obtain ⟨v,p,q⟩ := arrange n l.symm
  exact (depends h g a.symm).trans ((depends h k (b.trans q.symm)).trans (depends h g p))

theorem incompatible (c : 3 ≤ Fintype.card I) (o : I)
    (q : ∀ σ, (J σ).card = 2)
    (h : ∀ σ τ : Equiv.Perm I, ∀ i, i ≠ o → (σ i ∉ D τ ↔ τ i ∉ J σ)) : False := by
  obtain ⟨i,k,_⟩ := Witness.third c o o
  let σ := Equiv.refl I
  obtain ⟨x,hx⟩ := card_pos.mp (by rw [q]; decide : 0 < (J σ).card)
  have z : ¬ (univ : Finset I) ⊆ J σ := by
    intro m
    have := card_le_card m
    rw [card_univ,q] at this
    omega
  obtain ⟨y,_,hy⟩ := not_subset.mp z
  have w := h σ (Equiv.swap i x) i k
  rw [independent c h _ (Equiv.swap i y),h _ _ i k,Equiv.swap_apply_left,
    Equiv.swap_apply_left] at w
  exact w.mp hy hx

theorem disagree (c : 3 ≤ Fintype.card I) (o : I)
    {p q : Equiv.Perm I → Equiv.Perm I → I → Prop}
    (u : ∀ τ, ∃ D : Finset I, D.card = 2 ∧ ∀ σ i, i ≠ o → (p σ τ i ↔ σ i ∉ D))
    (v : ∀ σ, ∃ J : Finset I, J.card = 2 ∧ ∀ τ i, i ≠ o → (q σ τ i ↔ τ i ∉ J))
    (h : ∀ σ τ i, p σ τ i ↔ q σ τ i) : False := by
  choose D _ d using u
  choose J e f using v
  exact incompatible (D:=D) c o e fun σ τ i n =>
    (d τ σ i n).symm.trans ((h σ τ i).trans (f σ τ i n))

end FracDenom.SwitchRows
