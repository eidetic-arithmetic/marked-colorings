/-
Avoid a list and one additional slot, keeping the selected letter in the active part and fitting a whole background.
-/
import FracDenom.OrbitBins
import FracDenom.ClockRule

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}
open Pentagon (exchange)
variable {t w : Slot p a}



theorem spare_active (_hp : 2 ≤ p.h) (hw : w ≠ .inl q) (hq : q ∉ X.val) :
    ∃ Y : Active p, q ∈ Y.val ∧ Disjoint X.val Y.val ∧ ∀ y ∈ Y.val, w ≠ .inl y := by
  have hm := p.right.den
  let S := match w with
    | .inl y => insert y X.val
    | .inr _ => X.val
  have hs : S.card ≤ p.m+1 := by
    have hx := X.property
    unfold S
    split
    · exact (card_insert_le ..).trans (by omega)
    omega
  have ht : p.m ≤ Sᶜ.card := by
    rw [card_compl,show Fintype.card (Color p) = p.n from ZMod.card _]
    have := p.right.room
    omega
  have hu : {q} ⊆ Sᶜ := by
    rw [singleton_subset_iff,mem_compl]
    unfold S
    split <;> simp_all [eq_comm]
  obtain ⟨Y,hy,hv,he⟩ := exists_subsuperset_card_eq hu (by rw [card_singleton]; omega) ht
  have hh (y : Color p) (hy : y ∈ Y) : y ∉ X.val ∧ w ≠ .inl y := by
    have := mem_compl.mp (hv hy)
    unfold S at this
    split at this <;> simp_all [eq_comm]
  exact ⟨⟨Y,he⟩,singleton_subset_iff.mp hy,Finset.disjoint_right.mpr fun _ hy => (hh _ hy).1,
    fun _ hy => (hh _ hy).2⟩

theorem spare_bins (w : Slot p a) (i j : Site p) :
    ∃ σ : Equiv.Perm (Back p a), ∀ u ∈ bins a j, σ u ∉ bins a i ∧ w ≠ .inr (σ u) := by
  let S := match w with
    | .inl _ => bins a i
    | .inr y => insert y (bins a i)
  have hs : S.card ≤ p.h*a+a := by
    unfold S
    split
    · rw [bin_card]; omega
    next y =>
      have ht := card_insert_le y (bins a i)
      rw [bin_card] at ht
      have hv := y.2.isLt
      omega
  have ht : (bins a j).card ≤ Sᶜ.card := by
    rw [bin_card,card_compl,Fintype.card_prod,Fintype.card_fin,ZMod.card]
    have he := Nat.mul_le_mul_right a p.left.room
    rw [Nat.succ_mul,mul_assoc] at he
    omega

  obtain ⟨σ,hσ⟩ := Pentagon.fill _ ht
  refine ⟨σ,?_⟩
  intro u hu
  have hv := mem_compl.mp (hσ u hu)
  unfold S at hv
  split at hv <;> simp_all [eq_comm]

end FracDenom.Orbit
