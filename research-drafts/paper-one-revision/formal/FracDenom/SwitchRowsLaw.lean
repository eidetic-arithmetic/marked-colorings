/-
The two-switch identity and its failure for a majority on three different rows.
-/
import FracDenom.SwitchRowsChange

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}

def trial (H : (I → V) → (I → V) → Prop) (A C : I → V) (S : Finset I) :=
  H (changeAt A C S) (changeAt C A S)

def Law (H : (I → V) → (I → V) → Prop) (A C : I → V) :=
  ∀ ⦃i j⦄, i ≠ j →
    (trial H A C {i,j} ↔ trial H A C {i} ∧ trial H A C {j})

def Laws (H : (I → V) → (I → V) → Prop) (A C : I → V) (o : I) :=
  ∀ (σ τ : Equiv.Perm I), τ o = o → Law H (A ∘ σ) (C ∘ τ)

theorem Law.transfer (h : Law H A C)
    (v : ∀ S, trial H A C S ↔ trial K A C S) : Law K A C := by
  intro i j n
  rw [← v,← v,← v,h n]

theorem Laws.exchange (h : Laws H A C o)
    (v : ∀ A C, H A C ↔ K A C) : Laws K A C o := by
  intro σ τ q
  exact (h σ τ q).transfer fun _ => v _ _

theorem Laws.first (h : Laws H A C o) (σ : Equiv.Perm I) : Law H (A ∘ σ) C :=
  h σ (Equiv.refl _) rfl

theorem majority_inside (g : Split A C) (h : Law (fun A _ => Two A a b d) A C)
    (p : A i = a) (q : A j = b) (m : A k = d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have := h ij
  simp only [trial,Two,Both,still g _ p,still g _ q,still g _ m] at this
  simp [ij,Ne.symm ij,Ne.symm ik,Ne.symm jk] at this

theorem majority_out (g : Split A C) (h : Law (fun A _ => Two A a b d) A C)
    (p : A i = a) (q : A j = b) (m : C k = d)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  have := h ik
  simp only [trial,Two,Both,still g _ p,still g _ q,gained g _ m] at this
  simp [ik,Ne.symm ik,Ne.symm ij,jk] at this

end FracDenom.SwitchRows
