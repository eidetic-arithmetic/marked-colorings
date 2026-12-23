/-
A constant intersection across independent choices of the trimmed
lists already holds before trimming. A positive constant forces both
full lists to have the prescribed size.
-/
import FracDenom.JointMass

open Finset SimpleGraph
namespace FracDenom.FixedTrim

variable {Ω V : Type} [DecidableEq Ω] {A B : Finset Ω} {k x : ℕ}

def Constant (A B : Finset Ω) (k x : ℕ) :=
  ∀ P ⊆ A, P.card = k → ∀ Q ⊆ B, Q.card = k → (P ∩ Q).card = x

theorem Constant.flip (h : Constant A B k x) : Constant B A k x := by
  intro P hp hp' Q hq hq'
  rw [inter_comm]
  exact h Q hq hq' P hp hp'

theorem Constant.tight (h : Constant A B k x) (ha : k ≤ A.card) (hb : k ≤ B.card)
    (hx : 0 < x) : A.card = k := by
  by_contra hn
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq hb
  obtain ⟨u,hu,hu'⟩ := not_subset.mp
    (show ¬ A ⊆ Q from fun he => by have := card_le_card he; omega)
  have hw : k ≤ (A.erase u).card := by rw [card_erase_of_mem hu]; omega
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq hw
  have he := h P (hP.trans (erase_subset ..)) hp Q hQ hq
  obtain ⟨v,hv⟩ := card_pos.mp (he.symm ▸ hx : 0 < (P ∩ Q).card)
  have h₀ : (P ∩ Q).card ≤ P.card := card_le_card inter_subset_left
  have h₁ := card_erase_of_mem (mem_inter.mp hv).1
  have h₂ := card_erase_of_mem hv
  have h₃ : u ∉ P := fun g => (mem_erase.mp (hP g)).1 rfl
  have h₄ : (insert u (P.erase v) ∩ Q) = (P ∩ Q).erase v := by
    ext w
    by_cases e : w = u
    · simp [e,hu']
    simp [e, and_assoc]
  have h₅ := h (insert u (P.erase v))
    (insert_subset hu ((erase_subset ..).trans (hP.trans (erase_subset ..))))
    (by rw [card_insert_of_notMem (fun g => h₃ (mem_of_mem_erase g))]; omega)
    Q hQ hq
  rw [h₄] at h₅
  omega

theorem Constant.full (h : Constant A B k x) (ha : k ≤ A.card) (hb : k ≤ B.card)
    (hk : 0 < k) : (A ∩ B).card = x := by
  by_cases hx : 0 < x
  · exact h A (Subset.refl _) (h.tight ha hb hx) B (Subset.refl _) (h.flip.tight hb ha hx)
  by_contra hh
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨ua,ub⟩ := mem_inter.mp hu
  obtain ⟨P,hP,hp,hp'⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ua)
    (by rw [card_singleton]; omega) ha
  obtain ⟨Q,hQ,hq,hq'⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ub)
    (by rw [card_singleton]; omega) hb
  have hpq : 0 < (P ∩ Q).card :=
    card_pos.mpr ⟨u,mem_inter.mpr ⟨singleton_subset_iff.mp hP,singleton_subset_iff.mp hQ⟩⟩
  exact hx ((h P hp hp' Q hq hq') ▸ hpq)

variable {G : SimpleGraph V} {a b : V}

theorem all_choices [DecidableEq V] (C : V → Finset Ω) (hc : ∀ v, k ≤ (C v).card)
    (hs : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w)) (hne : a ≠ b)
    (he : ∀ f : Fold G Ω k, f.joint a b = x) : Constant (C a) (C b) k x := by
  intro P hp hp' Q hq hq'
  choose D hD hc' using fun v => exists_subset_card_eq (hc v)
  let F := fun v => if v = a then P else if v = b then Q else D v
  have tf (v) : F v ⊆ C v ∧ (F v).card = k := by
    unfold F
    split_ifs with t r
    · subst v; exact ⟨hp,hp'⟩
    · subst v; exact ⟨hq,hq'⟩
    exact ⟨hD v,hc' v⟩
  have e := he ⟨F,fun v => (tf v).2,fun v w g => (hs g).mono (tf v).1 (tf w).1⟩
  simpa only [Fold.joint,F,ite_true,ite_false,hne.symm] using e

end FracDenom.FixedTrim
