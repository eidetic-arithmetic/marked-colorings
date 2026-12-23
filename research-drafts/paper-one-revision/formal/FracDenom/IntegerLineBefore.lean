/-
Before the first tight fold only the immediate descent at price three can supplement the listed tests.
-/
import FracDenom.IntegerLineEliminate

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}

theorem too_early (h : Bounds c H) (ht : 0 < t)
    (hu : ∀ s, (s,c*s) ∈ H → c*t+1+2*s < c*s+2*t) :
    Entails H t (c*t+1) ↔ (t,c*t+1) ∈ H := by
  refine ⟨fun he => ?_,fun hx _ _ _ wh => wh _ hx⟩
  rcases (eliminate h ht).mp he with hh|⟨s,hs,hx,hm⟩
  · obtain ⟨V,j,G,-,-,wh,-,-,hk⟩ := sample (h.restrict (filter_subset _ H : tight c H ⊆ H)) ht
    refine (hk ?_ (hh V j G wh)).elim
    rintro ⟨a,b⟩ hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    change b = c*a at hb
    subst b
    exact hu _ hy
  have hl (a) (ha : (a,c*a) ∈ H) : t < a := by
    by_contra! hn
    have hw := Nat.mul_le_mul_left (c-2) hn
    rw [Nat.sub_mul,Nat.sub_mul] at hw
    have := hu a ha
    have := Nat.mul_le_mul_right t h.high
    omega
  let M : AddSubmonoid ℕ := {
    carrier := {r | r = 0 ∨ t < r}
    zero_mem' := Or.inl rfl
    add_mem' := by
      intro a b ha hb
      change a = 0 ∨ t < a at ha
      change b = 0 ∨ t < b at hb
      change a+b = 0 ∨ t < a+b
      omega }
  have hn : t-s = 0 ∨ t < t-s :=
    sums_le M (fun _ ha => Or.inr (hl _ ha)) hm
  rwa [show s = t by omega] at hx

theorem separate (hc : 3 ≤ c) (hs : t < s) (hd : c = 3 → s ≠ t+1) :
    c*t+1+2*s < c*s+2*t := by
  by_cases e : c = 3
  · subst c; have := hd rfl; omega
  have hl := Nat.mul_le_mul_left (c-2) hs
  rw [Nat.mul_succ,Nat.sub_mul,Nat.sub_mul] at hl
  omega

theorem before (h : Bounds c H) (ht : 0 < t) (hu : ∀ s, (s,c*s) ∈ H → t < s) :
    Entails H t (c*t+1) ↔ (t,c*t+1) ∈ H ∨ c = 3 ∧ (t+1,c*(t+1)) ∈ H := by
  constructor
  · intro e
    by_cases he : c = 3 ∧ (t+1,c*(t+1)) ∈ H
    · exact Or.inr he
    refine Or.inl ((too_early h ht ?_).mp e)
    intro s hs
    exact separate h.high (hu _ hs) (fun hc eq => he ⟨hc,eq ▸ hs⟩)
  rintro (hh|⟨rfl,hh⟩) V j G wh
  · exact wh _ hh
  have hf : HasFold G (t+1) (3*t+1+2) := by
    rw [show 3*t+1+2 = 3*(t+1) by omega]
    exact wh _ hh
  exact Descent.lower (by omega) hf

theorem strict (hc : 3 ≤ c) (ht : 0 < t)
    (h : ∀ x ∈ H, 0 < x.1 ∧ c*x.1 < x.2) :
    Entails H t (c*t+1) ↔ (t,c*t+1) ∈ H :=
  too_early ⟨hc,fun _ hx => (h _ hx).1,fun _ hx => (h _ hx).2.le⟩ ht
    fun _ hx => ((Nat.lt_irrefl _) (h _ hx).2).elim

end FracDenom.IntegerLine
