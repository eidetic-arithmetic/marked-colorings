/-
The two-sided price bound. Tightness decides the lower endpoint.
The upper endpoint is available at every fold, so on the entire
strip of overlaps within 2^h of the line the price is exact.
-/
import FracDenom.MeterCore
import FracDenom.FoldPrice

open SimpleGraph

namespace FracDenom.Meter
open Direct

variable {A : Type} [Fintype A] [DecidableEq A] {G : SimpleGraph A}
    {x y : A} {h u v s z n : ℕ}

def low (u v s z : ℕ) := if z*v = u*s then 3*s else 3*s+1

noncomputable def excess (h u v s z : ℕ) :=
  ⌈|(z:ℝ) - u*((s:ℝ)/v)| / (2:ℝ)^h⌉₊

omit [Fintype A] [DecidableEq A] in
lemma forget (p : pairCount G x y s n z) : HasFold G s n := by
  obtain ⟨Ω,i,_,f,e,-⟩ := p
  exact ⟨Ω,i,e,⟨f⟩⟩

lemma range (hu : u ≤ v) (hv : 0 < v) (s : ℕ) :
    0 ≤ u*((s:ℝ)/v) ∧ u*((s:ℝ)/v) ≤ s := by
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (Nat.cast_nonneg _)

namespace Response
variable (e : Response h u v G x y)
include e

theorem chi (hv : 0 < v) : fracChromaticNumber G = 3 := by
  have he := forget (e.exact 1)
  rw [mul_one] at he
  apply le_antisymm ((he.ratio hv).trans_eq ?_) e.lower
  push_cast
  field_simp

theorem floor (a : HasFold G s n) : 3*s ≤ n := by
  have hl := (mul_le_mul_of_nonneg_right e.lower (Nat.cast_nonneg s)).trans (foldPrice.lower G s)
  exact le_trans (by exact_mod_cast hl : 3*s ≤ foldPrice G s) a.bound

theorem tight (hv : 0 < v) (a : pairCount G x y s (3*s) z) : z*v = u*s := by
  by_cases hs : 0 < s
  · obtain ⟨l,hl⟩ := Occurs.toInt a
    have hi := e.read (l.toFrac hs) (by rw [IntColoring.toFrac_weight]; norm_num)
    rw [IntColoring.toFrac_event,div_eq_div_iff (by positivity) (by positivity)] at hi
    rw [← show intEvent l.w {x} {y} = z from hl ()]
    exact_mod_cast hi
  · obtain ⟨Ω,i,j,f,_,he⟩ := a
    have hl : z ≤ s := (show f.joint x y = z from he ()) ▸
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (f.size x)
    simp [show z = 0 by omega,show s = 0 by omega]

theorem line (hv : 0 < v) (hr : u.Coprime v) (he : z*v = u*s) :
    pairCount G x y s (3*s) z := by
  have hd : v ∣ s := hr.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left _ _)
  obtain ⟨a,rfl⟩ := hd
  have : z = u*a := Nat.eq_of_mul_eq_mul_right hv (he.trans (by ring))
  rw [this]; exact e.exact _

theorem lower_bound (hv : 0 < v) (a : pairCount G x y s n z) : low u v s z ≤ n := by
  have hf := e.floor (forget a)
  unfold low
  split
  · exact hf
  · have : n ≠ 3*s := fun he => ‹z*v ≠ u*s› (e.tight hv (he ▸ a))
    omega

theorem upper_bound (hv : 0 < v) (hr : u.Coprime v) (hz : z ≤ s) :
    pairCount G x y s (3*s+excess h u v s z) z := by
  by_cases hd : 1 ≤ excess h u v s z
  · apply e.spare hz hd
    rw [mul_comm ((2:ℝ)^h)]
    exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  · have he : excess h u v s z = 0 := by omega
    rw [he,add_zero]
    apply e.line hv hr
    have hl := Nat.ceil_le.mp he.le
    rw [Nat.cast_zero,div_le_iff₀ (by positivity),zero_mul,abs_nonpos_iff,sub_eq_zero,
      ← mul_div_assoc,eq_div_iff (by positivity)] at hl
    exact_mod_cast hl

theorem minimum (hv : 0 < v) (hr : u.Coprime v) (hz : z ≤ s)
    (he : |(z:ℝ) - u*((s:ℝ)/v)| ≤ 2^h) :
    LeastPalette G x (single y) s (fun _ => z) (low u v s z) := by
  refine ⟨?_,fun _ a => e.lower_bound hv a⟩
  unfold low
  split
  · exact e.line hv hr ‹_›
  · exact e.spare hz le_rfl (by simpa using he)

theorem price (hu : u ≤ v) (hv : 0 < v) (hr : u.Coprime v) (s : ℕ) :
    foldPrice G s = if v ∣ s then 3*s else 3*s+1 := by
  have hl := e.floor (foldPrice.has G s)
  split
  · obtain ⟨k,rfl⟩ := ‹v ∣ s›
    exact (forget (e.exact k)).bound.antisymm hl
  · obtain ⟨ha,hb⟩ := range hu hv s
    have h0 := Near.floor ha
    have h1 : |(↑⌊u*((s:ℝ)/v)⌋₊:ℝ)-u*((s:ℝ)/v)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [h0.1,h0.2]
    have h2 := e.spare (h0.le ha hb) (d := 1) le_rfl
      (h1.trans (by simpa using one_le_pow₀ (n := h) (by norm_num : (1:ℝ) ≤ 2)))
    apply (forget h2).bound.antisymm
    have hn : foldPrice G s ≠ 3*s := by
      intro he
      obtain ⟨Ω,i,hm,⟨f⟩⟩ := foldPrice.has G s
      classical
      have h3 := e.tight hv (s := s) (z := f.joint x y)
        ⟨Ω,i,inferInstance,f,hm.trans he,fun _ => rfl⟩
      exact ‹¬ v ∣ s› (hr.symm.dvd_of_dvd_mul_left (by rw [← h3]; exact dvd_mul_left _ _))
    omega

end Response
end FracDenom.Meter
