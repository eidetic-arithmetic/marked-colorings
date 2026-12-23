/-
An arbitrarily large failure of just one price bound can always
be reduced to one unit. Give a critical edge length to work with
and move one vacant name before restoring it.
-/
import FracDenom.ErasureProduct
import FracDenom.ScalarCriterion
import FracDenom.VacancyCount

open SimpleGraph Finset
namespace FracDenom.Erasure
open Girth Swing Critical Selection Interpolation

variable {V : Type} [Fintype V] {G : SimpleGraph V} {t n : ℕ} {f : ℕ → ℕ}

theorem close_one (hc : G.Connected) (hn : 2*t ≤ n) (hu : n < foldPrice G t)
    (hg : ((2*t+1 : ℕ) : ℕ∞) ≤ G.egirth) :
    ∃ H ≤ G, foldPrice H t = n+1 := by
  classical
  obtain ⟨H,x,y,hh,hd,hm,hj,hf,hx⟩ := extract hc hn hu
  have hp : Place H x y (2*t) (Fintype.card V) :=
    ⟨hh,hd,hm,fun _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card,
      hg.trans (egirth_anti hj)⟩
  obtain ⟨Ω,i,he,⟨u⟩⟩ := hf
  have hc' : pairCount H x y t n (u.joint x y) :=
    ⟨_,i,inferInstance,u,he,fun _ => rfl⟩
  have hz := u.joint_le x y
  have ht : pairCount H x y t (n+1) 0 :=
    Distance.move hc' hn hp.far (Nat.zero_le _) (by omega) (by omega)
  exact ⟨_,hj,le_antisymm ((pairCount.join_iff hd).mp ht).bound
    (Nat.lt_of_not_ge fun e => hx (foldPrice.le.mp e))⟩

theorem squeeze (hf : Price f) (hc : G.Connected) (hn : 2*t ≤ f t)
    (hu : f t < foldPrice G t) (hb : ∀ s, s ≠ t → foldPrice G s ≤ f s) :
    Price (bump f t) := by
  classical
  have hnt : Nontrivial V := by
    have hh := hu.trans_le (HasFold.each G t).bound
    refine Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge fun he => ?_)
    have := Nat.mul_le_mul_left t he
    omega
  have he : DegLE G (Fintype.card V) :=
    fun _ => (Set.ncard_le_card _).trans_eq Nat.card_eq_fintype_card
  obtain ⟨U,hs,_,hg,hc',_⟩ := uniform_host he 1 (2*t+1)
  obtain ⟨H,hh,ht⟩ := close_one (hc' hnt hc) hn (hu.trans_eq (hs.prices t).symm) hg
  convert hf.maximum (show Price (foldPrice H) from ⟨_,inferInstance,H,fun _ => rfl⟩) using 1
  funext s
  rcases eq_or_ne s t with rfl|hx
  · simp [bump,ht]
  have hl := (restrict_fold hh (foldPrice.has U s)).bound
  rw [hs.prices] at hl
  simp [bump,hx,max_eq_left (hl.trans (hb s hx))]

end FracDenom.Erasure
