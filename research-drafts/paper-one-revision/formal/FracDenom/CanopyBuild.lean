/-
Choose the internal graphs in sequence, measuring all distances
in the current graph with every external switch on.
-/
import FracDenom.CanopyFrame

open Finset SimpleGraph
namespace FracDenom.Canopy
open Girth Rings

variable {V : Type} [Fintype V] {p k b g : ℕ} {S : Finset V} {R : SimpleGraph V}
    {B : V → Slot V} {J : Blocks B}

structure Machine (R : SimpleGraph V) (S : Finset V) (p k b g : ℕ)
    (B : V → Slot V) (J : Blocks B) : Prop where
  order : Fintype.card (Hub B) ≤ charge R S p g (degree p b)
  plain : ∀ v ∉ S, Subsingleton (B v).X
  good : ∀ v, Good p k (v ∈ S) (B v) (J v)
  deg : DegLE (net B J R) (degree p b)
  wide : g ≤ (net B J R).egirth
  layout : Layout R S p k g (degree p b) B

theorem Layout.stage (h : Layout R S p k g (degree p b) B) (hr : Base R S b g) (s : Finset V) :
    ∃ J : Blocks B, (∀ v ∈ s, Good p k (v ∈ S) (B v) (J v)) ∧ (∀ v ∉ s, J v = ⊥) ∧
      (∀ v, DegLE (J v) (limit p)) ∧ g ≤ (net B J R).egirth := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊥,by simp,fun _ _ => rfl,?_,
      (h.girth hr).trans (egirth_anti (sup_le le_rfl ?_))⟩
    · intro v x
      rw [← card_nbr]
      exact (card_eq_zero.mpr (eq_empty_of_forall_notMem (fun _ hi =>
        False.elim (mem_nbr.mp hi)))).le.trans (Nat.zero_le _)
    · rintro x y ⟨_,e⟩
      obtain ⟨_,_,f,-⟩ := (map_adj ..).mp e
      exact False.elim f
  | @insert v t hv ih =>
    obtain ⟨J,hj,he,hd,hw⟩ := ih
    have bound (Q : SimpleGraph (B v).X) (hq : DegLE Q (limit p)) :
        ∀ w, DegLE (Function.update J v Q w) (limit p) := by
      intro w
      by_cases e : w = v
      · subst w; rw [Function.update_self]; exact hq
      rw [Function.update_of_ne e]
      exact hd w
    obtain ⟨Q,hq,hq',hw'⟩ := h.install v (net B J R) (attach B v) hw (fun Q hQ => by
      rw [← add_block v (he v hv)]
      exact deg_net (h.deg hr) (bound Q hQ))
    refine ⟨Function.update J v Q,?_,?_,bound Q hq',?_⟩
    · intro w e
      rcases mem_insert.mp e with rfl|ew
      · rw [Function.update_self]; exact hq
      rw [Function.update_of_ne (fun h : w = v => hv (h ▸ ew))]
      exact hj w ew
    · intro w e
      rw [Function.update_of_ne (fun h : w = v => e (mem_insert.mpr (Or.inl h)))]
      exact he w (fun hw => e (mem_insert.mpr (Or.inr hw)))
    · rw [add_block v (he v hv)]
      exact hw'

theorem build (h : Ratio p k) (hr : Base R S b g) :
    ∃ (B : V → Slot V) (J : Blocks B), Machine R S p k b g B J := by
  obtain ⟨B,hb,hc⟩ := layout h R S g (degree p b)
  obtain ⟨J,hj,_,hd,hw⟩ := hb.stage hr univ
  exact ⟨B,J,hc,hb.plain,fun v => hj v (mem_univ _),deg_net (hb.deg hr) hd,hw,hb⟩

theorem Machine.setting (h : Machine R S p k b g B J) {F : SimpleGraph V} (hf : F ≤ R) :
    DegLE (net B J F) (degree p b) ∧ g ≤ (net B J F).egirth :=
  ⟨DegLE.mono (net_mono J hf) h.deg,h.wide.trans (egirth_anti (net_mono J hf))⟩

end FracDenom.Canopy
