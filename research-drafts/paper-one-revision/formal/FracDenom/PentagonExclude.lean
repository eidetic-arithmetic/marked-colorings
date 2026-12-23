/-
A list omitting the chosen letter misses an admissible
patch at the next site, even with the active triple fixed.
-/
import FracDenom.PentagonBins
import FracDenom.PentagonRelabel

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}
variable {U : Site → ListAt a → Prop} {f : Slot a ≃ Name a} {q : Color}

theorem space (e : Slot a ≃ Name a) (X : ListAt a) (j : Site) :
    (bins a j).card ≤ (univ.filter (fun u : Back a => e (.inr u) ∉ X.val)).card := by
  have hc : (bins a j).card = 2*a := by
    rw [bins,card_product,card_pair,card_univ,Fintype.card_fin]
    exact (show ∀ i : Site, i ≠ i-1 by decide +kernel) j
  have hf := card_filter_add_card_filter_not (s := univ)
    (fun u : Back a => e (.inr u) ∈ X.val)
  have hm : (univ.filter (fun u : Back a => e (.inr u) ∈ X.val)).card ≤ fold a := by
    refine le_trans ?_ X.property.le
    exact card_le_card_of_injOn (fun u : Back a => e (.inr u))
      (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ h => Sum.inr.inj (e.injective h))
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,show Fintype.card Site = 5 by decide] at hf
  unfold fold at hm
  omega

theorem beside (e : Slot a ≃ Name a) (X : ListAt a) (j : Site) (hx : e (.inl q) ∉ X.val) :
    ∃ σ : Equiv.Perm (Back a), Disjoint X.val (patch (arrange e σ) j q).val := by
  obtain ⟨σ,hσ⟩ := fill _ (space e X j)
  refine ⟨σ,Finset.disjoint_left.mpr ?_⟩
  intro x h
  obtain ⟨b|w,rfl⟩ := (arrange e σ).surjective x
  · rw [active]
    intro he
    subst b
    exact hx h
  rw [bin]
  intro hu
  have hw : w ∈ bins a j := by
    rw [bins,mem_product,mem_insert,mem_singleton]
    refine ⟨?_,mem_univ _⟩
    rcases hu with hv|⟨_,hv⟩
    · exact Or.inl hv.symm
    exact Or.inr (eq_sub_iff_add_eq.mpr hv.symm)
  exact (mem_filter.mp (hσ w hw)).2 h

theorem Forced.excludes (hh : Forced V e q) (h : Test V)
    (i : Site) (X : ListAt a) (hx : V i X) : e (.inl q) ∈ X.val := by
  by_contra hn
  obtain ⟨σ,hd⟩ := beside e X (i+2) hn
  exact h.blocked hd hx ((hh.rearrange h σ _ _).mpr rfl)

end FracDenom.Pentagon
