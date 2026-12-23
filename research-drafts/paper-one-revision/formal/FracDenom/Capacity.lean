/-
Assigning both zero and one capacities controls each wire from below
and above. Assigning a capacity to each letter controls total variation.
-/
import FracDenom.TrialPack

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors LPBasis
noncomputable section
open Classical
variable {W C E I : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] {Y : Sys W C E} {s d : ℕ} {x : W → ℝ}
    {p : (W → Bool) → ℝ}

lemma Image.alphabet (h : Image Y x) :
    ∃ p : (W → Bool) → ℝ, Y.Meets p id ∧ ∀ w, mass p id w = x w := by
  obtain ⟨Ω,_,μ,σ,hμ,he⟩ := h
  let p a := ∑ i ∈ univ.filter (fun i => σ i = a), μ i
  have hn (a) : 0 ≤ p a := sum_nonneg fun _ _ => hμ.nonneg _
  have hl : law μ σ = law p id := by
    funext k
    rw [law,law,← sum_fiberwise univ σ (fun i => μ i * k (σ i))]
    refine sum_congr rfl fun a _ => ?_
    unfold p
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl
  refine ⟨p,hμ.sameLaw hn hl,fun w => ?_⟩
  rw [← law_indicator,← hl,law_indicator,he]

lemma scaled_total (h : Y.Meets p id) (s : ℕ) :
    ∑ a, (s:ℝ) * p a = s := by rw [← Finset.mul_sum,h.total,mul_one]

lemma scaled_balanced (h : Y.Meets p id) (s : ℕ) :
    Balanced (comparison Y) (fun a => (s:ℝ) * p a) := by
  intro w
  rw [comparison_eq,← Finset.mul_sum,← Finset.mul_sum]
  have he := rep_value Y (mass p id) h.count w
  change _ * mass p id w - _ * mass p id (rep Y w) = 0
  rw [he,sub_self]

theorem capacity [Fintype I] (h : Y.Meets p id)
    (T : I → Finset (W → Bool)) (b : I → ℕ)
    (hc : overload T (fun a => (s:ℝ) * p a) b ≤ (Fintype.card W + 1 : ℝ) * d) :
    ∃ z : (W → Bool) → ℕ, Valid Y z ∧ (∀ i, ∑ a ∈ T i, z a ≤ b i) ∧
      (∑ a, z a) ≤ s ∧ s - (∑ a, z a) ≤ allowance (Fintype.card W) d := by
  let X a := (s : ℝ) * p a
  obtain ⟨z,hz,hb,ht,hl⟩ := peel (comparison_bound Y)
    (fun a => mul_nonneg (Nat.cast_nonneg s) (h.nonneg a)) (scaled_balanced h s) T b
  have he : ∑ a, X a = (s : ℝ) := scaled_total h s
  have hle : ∑ a, z a ≤ s := by
    have hh : ∑ a, (z a:ℝ) ≤ s := (sum_le_sum fun a _ => hz a).trans_eq he
    exact_mod_cast hh
  refine ⟨z,⟨fun a ha => h.ok a ?_,hb⟩,ht,hle,?_⟩
  · intro hp
    have hh := hz a
    rw [hp,mul_zero] at hh
    exact ha (by simpa using hh)
  · have hs : (LPBasis.supp X).card ≤ 2^(Fintype.card W) :=
      (card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_bool])
    have hh : ((LPBasis.supp X).card : ℝ) ≤ 2^(Fintype.card W) := by exact_mod_cast hs
    have hu : (s : ℝ) - (∑ a, z a : ℕ) ≤
        (2^(Fintype.card W) + (Fintype.card W:ℝ) + (Fintype.card W + 1 : ℝ) * d) *
        rayBound (Fintype.card W+1) := by
      rw [scaled_total h] at hl
      refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      exact add_le_add (hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hc
    rw [← Nat.cast_sub hle] at hu
    unfold allowance
    exact_mod_cast hu

lemma level_sum {K : Type} [AddCommMonoid K] (p : (W → Bool) → K) (w : W) :
    ∑ a ∈ level w true, p a + ∑ a ∈ level w false, p a = ∑ a, p a := by
  simpa [level] using sum_filter_add_sum_filter_not univ (fun a : W → Bool => a w = true) p

def slots (s : ℕ) (z : W → ℕ) (i : W × Bool) := if i.2 then z i.1 else s - z i.1

lemma slots_overload (h : Y.Meets p id) (he : ∀ w, mass p id w = x w)
    {z : W → ℕ} (hz : ∀ w, z w ≤ s) :
    overload (fun i : W × Bool => level i.1 i.2) (fun a => (s:ℝ) * p a) (slots s z) =
      ∑ w, |s * x w - z w| := by
  rw [overload,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  let X a := (s:ℝ) * p a
  have h₁ : ∑ a ∈ level w true, X a = s * x w := by
    unfold X; rw [← Finset.mul_sum,← he]; rfl
  have h₀ : ∑ a ∈ level w false, X a = (s:ℝ) - s * x w := by
    have ht := (level_sum X w).trans (scaled_total h s)
    linarith
  rw [Fintype.sum_bool]
  simp only [slots,ite_true,Bool.false_eq_true,ite_false,Nat.cast_sub (hz w)]
  rw [h₁,h₀]
  rcases le_total ((s:ℝ) * x w) (z w : ℝ) with hl|hl
  · rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith),max_eq_right (by linarith)]
    ring

/-- Keep a valid word and leave enough free slots for each required
one and each required zero, simultaneously. -/
theorem Image.close_counts (h : Image Y x) {z : W → ℕ} (hz : ∀ w, z w ≤ s)
    (hc : ∑ w, |s * x w - z w| ≤ (Fintype.card W + 1 : ℝ) * d) :
    ∃ t ≤ s, ∃ y : W → ℕ, Attains Y t y ∧ s-t ≤ allowance (Fintype.card W) d ∧
      ∀ w, y w ≤ z w ∧ z w ≤ y w + (s-t) := by
  obtain ⟨p,hp,he⟩ := h.alphabet
  obtain ⟨m,hv,hcap,ht,hd⟩ := capacity (d := d) hp _ _ ((slots_overload hp he hz).trans_le hc)
  refine ⟨_,ht,_,hv.attains,hd,fun w => ?_⟩
  have h₁ : ∑ a ∈ level w true, m a ≤ z w := hcap (w,true)
  have h₀ : ∑ a ∈ level w false, m a ≤ s - z w := hcap (w,false)
  have := level_sum m w
  have := hz w
  exact ⟨h₁,by omega⟩

def variation (p : (W → Bool) → ℝ) (σ : Fin s → W → Bool) :=
  ∑ a, max ((s:ℝ) * p a - hist σ univ a) 0

lemma twice_variation (h : Y.Meets p id) (σ : Fin s → W → Bool) :
    2 * variation p σ = ∑ a, |(s:ℝ) * p a - hist σ univ a| := by
  have he (u : ℝ) : |u| = 2 * max u 0 - u := by
    rcases le_total u 0 with hu|hu
    · rw [abs_of_nonpos hu,max_eq_right hu]; ring
    · rw [abs_of_nonneg hu,max_eq_left hu]; ring
  simp only [he,sum_sub_distrib,← Finset.mul_sum,variation]
  rw [h.total,← Nat.cast_sum,hist_total,card_univ,Fintype.card_fin,mul_one,sub_self,sub_zero]

theorem close_law (h : Y.Meets p id) {σ : Fin s → W → Bool}
    (hc : variation p σ ≤ (Fintype.card W + 1 : ℝ) * d) :
    Keeps Y σ (allowance (Fintype.card W) d) := by
  obtain ⟨z,hv,hcap,-,hl⟩ := capacity (d := d) (s := s) h (fun a => {a}) (hist σ univ)
    (by simpa only [overload,variation,sum_singleton] using hc)
  exact Keeps.of_valid hv (by simpa using hcap) hl

end
end FracDenom.Direct
