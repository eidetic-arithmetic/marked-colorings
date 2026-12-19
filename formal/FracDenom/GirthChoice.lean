/-
Method of conditional expectations on an adaptive finite tree.
An event can disappear in a child but cannot be created by the step.
-/
import FracDenom.Prelude

open Finset Classical
namespace FracDenom.Girth

variable {I E S : Type} (events : Finset E) (bad : S → E → Prop) (rate : I → E → ℝ)

noncomputable def risk (s : Finset I) (v : S) :=
  ∑ e ∈ events, if bad v e then ∏ i ∈ s, rate i e else 0

theorem avoid (Ω : Type) (inv : Finset I → S → Prop)
    (nonneg : ∀ i e, 0 ≤ rate i e)
    (step : ∀ (i : I) (s : Finset I), i ∉ s → ∀ v, inv (insert i s) v →
      ∃ (menu : Finset Ω) (child : Ω → S), menu.Nonempty ∧ (∀ t ∈ menu, inv s (child t)) ∧
        ∀ e ∈ events, (∀ t ∈ menu, bad (child t) e → bad v e) ∧
          ↑(menu.filter (fun t => bad (child t) e)).card ≤ (menu.card : ℝ) * rate i e)
    {s : Finset I} {v : S} (h : inv s v) (hb : risk events bad rate s v < 1) :
    ∃ u, inv ∅ u ∧ ∀ e ∈ events, ¬ bad u e := by
  induction s using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨v,h,fun e he hp => ?_⟩
    have : 1 ≤ risk events bad rate ∅ v := by
      unfold risk
      simpa [hp] using single_le_sum (s := events)
        (f := fun e => if bad v e then ∏ i ∈ (∅ : Finset I), rate i e else (0:ℝ))
        (fun e _ => by simp; split <;> norm_num) he
    exact hb.not_ge this
  | @insert i s hi ih =>
    obtain ⟨menu,child,hm,hchild,hh⟩ := step i s hi v h
    have est : ∑ t ∈ menu, risk events bad rate s (child t) ≤
        (menu.card:ℝ) * risk events bad rate (insert i s) v := by
      unfold risk
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro e he
      obtain ⟨hp,hq⟩ := hh e he
      by_cases ha : bad v e
      · rw [ite_eq_left ha,prod_insert hi,← mul_assoc,← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hq (prod_nonneg fun i _ => nonneg i e)
      · rw [ite_eq_right ha,mul_zero]
        exact le_of_eq (sum_eq_zero fun t ht => ite_eq_right (mt (hp t ht) ha))
    have hc : 0 < (menu.card:ℝ) := by exact_mod_cast card_pos.mpr hm
    have hl : ∑ t ∈ menu, risk events bad rate s (child t) < ∑ _ ∈ menu, (1:ℝ) := by
      simpa using est.trans_lt (mul_lt_mul_of_pos_left hb hc)
    obtain ⟨t,ht,hu⟩ := exists_lt_of_sum_lt hl
    exact ih (hchild t ht) hu

theorem avoid_of_sum (Ω : Type) (inv : Finset I → S → Prop)
    (nonneg : ∀ i e, 0 ≤ rate i e)
    (step : ∀ (i : I) (s : Finset I), i ∉ s → ∀ v, inv (insert i s) v →
      ∃ (menu : Finset Ω) (child : Ω → S), menu.Nonempty ∧ (∀ t ∈ menu, inv s (child t)) ∧
        ∀ e ∈ events, (∀ t ∈ menu, bad (child t) e → bad v e) ∧
          ↑(menu.filter (fun t => bad (child t) e)).card ≤ (menu.card : ℝ) * rate i e)
    {s : Finset I} {v : S} (h : inv s v) (hb : ∑ e ∈ events, ∏ i ∈ s, rate i e < 1) :
    ∃ u, inv ∅ u ∧ ∀ e ∈ events, ¬ bad u e := by
  apply avoid events bad rate Ω inv nonneg step h
  refine lt_of_le_of_lt (sum_le_sum fun e _ => ?_) hb
  split
  · exact le_rfl
  exact prod_nonneg fun i _ => nonneg i e

end FracDenom.Girth
