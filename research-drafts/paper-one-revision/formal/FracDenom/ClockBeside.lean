/-
Avoid a list and one additional slot, keeping the selected letter in the active part and fitting a whole background.
-/
import FracDenom.ClockBins

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}
variable {t w : Slot h a}

theorem one_extra [DecidableEq Ω] (x y : Ω) (D : Finset Ω) :
    ∃ t, (t = x ∨ t = y) ∧ ∀ z ∈ D, Equiv.swap x y z ∈ insert t D := by
  by_cases hx : x ∈ D
  · refine ⟨y,Or.inr rfl,fun z hz => ?_⟩
    rw [Equiv.swap_apply_def,mem_insert]
    split_ifs <;> tauto
  refine ⟨x,Or.inl rfl,fun z hz => ?_⟩
  rw [Equiv.swap_apply_def,mem_insert,ite_eq_right (show z ≠ x by rintro rfl; contradiction)]
  split_ifs <;> tauto

theorem spare_active (hp : 3 ≤ h) (hw : w ≠ .inl q) (hq : q ∉ X.val) :
    ∃ Y : Active h, q ∈ Y.val ∧ Disjoint X.val Y.val ∧ ∀ y ∈ Y.val, w ≠ .inl y := by
  let S := match w with
    | .inl y => insert y X.val
    | .inr _ => X.val
  have hs : S.card ≤ h-1+1 := by
    have hx := X.property
    unfold S
    split
    · exact (card_insert_le ..).trans (by omega)
    omega
  have ht : h-1 ≤ Sᶜ.card := by
    rw [card_compl,show Fintype.card (Color h) = period (h-1) from ZMod.card _]
    unfold period at *
    omega
  have hu : {q} ⊆ Sᶜ := by
    rw [singleton_subset_iff,mem_compl]
    unfold S
    split <;> simp_all [eq_comm]
  obtain ⟨Y,hy,hv,he⟩ := exists_subsuperset_card_eq hu (by rw [card_singleton]; omega) ht
  have hh (y : Color h) (hy : y ∈ Y) : y ∉ X.val ∧ w ≠ .inl y := by
    have := mem_compl.mp (hv hy)
    unfold S at this
    split at this <;> simp_all [eq_comm]
  exact ⟨⟨Y,he⟩,singleton_subset_iff.mp hy,Finset.disjoint_right.mpr fun _ hy => (hh _ hy).1,
    fun _ hy => (hh _ hy).2⟩

theorem spare_bins (w : Slot h a) (i j : Site h) :
    ∃ σ : Equiv.Perm (Back h a), ∀ u ∈ bins a j, σ u ∉ bins a i ∧ w ≠ .inr (σ u) := by
  let S := match w with
    | .inl _ => bins a i
    | .inr y => insert y (bins a i)
  have hs : S.card ≤ h*a+a := by
    unfold S
    split
    · rw [bin_card]; omega
    next y =>
      have ht := card_insert_le y (bins a i)
      rw [bin_card] at ht
      have hv := y.2.isLt
      omega
  have ht : (bins a j).card ≤ Sᶜ.card := by
    rw [bin_card,card_compl,Fintype.card_prod,Fintype.card_fin,ZMod.card,period,add_mul,mul_assoc,
      one_mul]
    omega
  obtain ⟨σ,hσ⟩ := Pentagon.fill _ ht
  refine ⟨σ,?_⟩
  intro u hu
  have hv := mem_compl.mp (hσ u hu)
  unfold S at hv
  split at hv <;> simp_all [eq_comm]

end FracDenom.OddPal
