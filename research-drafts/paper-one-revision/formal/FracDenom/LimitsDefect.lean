/-
Finite upper tests for an arbitrary sequence that attains a minimum ratio.
-/
import FracDenom.ErasureProduct

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}

def Best (u : ℕ → ℕ) (q : ℕ) : Prop :=
  0 < q ∧ ∀ t, u q * t ≤ q * u t

def LocalPrice (f : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ g, Price g ∧ ∀ s ≤ L, g s = f s

theorem series (hf : Price f) : PriceSeries f := by
  refine ⟨?_,hf.subadd⟩
  obtain ⟨V,i,G,h⟩ := hf
  rw [← h,(foldPrice.series G).zero]

theorem localSeries (h : LocalPrice f) : PriceSeries f := by
  constructor
  · obtain ⟨g,w,e⟩ := h 0
    rw [← e 0 le_rfl,(series w).zero]
  intro s t
  obtain ⟨g,w,e⟩ := h (s+t)
  rw [← e _ le_rfl,← e s (by omega),← e t (by omega)]
  exact w.subadd ..

theorem minimum (hf : Price f) : ∃ q, Best f q := by
  classical
  obtain ⟨V,i,G,h⟩ := hf
  obtain ⟨q,hq,ht,-⟩ := small_tight_fold G
  refine ⟨q,hq,fun s => ?_⟩
  rw [← h,← h]
  have he := foldPrice.tight_iff.mp ht
  have hl := foldPrice.lower G s
  have hi : (foldPrice G q : ℝ)*s ≤ (q:ℝ)*foldPrice G s := by
    rw [he,mul_right_comm,mul_comm _ (q:ℝ)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  exact_mod_cast hi

def gap (u : ℕ → ℕ) (q t : ℕ) : ℕ := q * u t - u q * t

theorem residue (hq : 0 < q) (u : ℕ → ℕ) (i : Fin q) :
    ∃ t, 0 < t ∧ t % q = i.val ∧
      ∀ s, 0 < s → s % q = i.val → gap u q t ≤ gap u q s := by
  classical
  have hw : ∃ d, ∃ s, 0 < s ∧ s % q = i.val ∧ gap u q s = d :=
    ⟨_,i.val + q,by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt],rfl⟩
  obtain ⟨t,ht,he,hd⟩ := Nat.find_spec hw
  exact ⟨t,ht,he,fun s hs e => hd.trans_le (Nat.find_min' hw ⟨s,hs,e,rfl⟩)⟩

theorem cheaper (h : Best u q) (ht : t ≤ s) (he : t % q = s % q)
    (hd : gap u q t ≤ gap u q s) :
    ∃ m, s = t + m*q ∧ u t + m*u q ≤ u s := by
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' ht).mp he
  have e : s = t + m*q := by rw [mul_comm]; omega
  refine ⟨m,e,Nat.le_of_mul_le_mul_left ?_ h.1⟩
  have ha := h.2 s
  have hb := h.2 t
  unfold gap at hd
  have z : q*(u t + m*u q) + u q*t = q*u t + u q*s := by rw [e]; ring
  omega

theorem basis (h : Best u q) :
    ∃ L, q ≤ L ∧ ∀ s, L < s → ∃ t, 0 < t ∧ t ≤ L ∧
      ∃ m, s = t + m*q ∧ u t + m*u q ≤ u s := by
  choose r hr he hw using residue h.1 u
  refine ⟨max q (univ.sup r),le_max_left ..,fun s hs => ?_⟩
  let i : Fin q := ⟨s % q,Nat.mod_lt s h.1⟩
  have hi := (le_sup (f := r) (mem_univ i)).trans (le_max_right q _)
  exact ⟨r i,hr i,hi,cheaper h (hi.trans hs.le) (he i) (hw i _ (by omega) rfl)⟩

def Through (f u : ℕ → ℕ) (L : ℕ) := ∀ s, 0 < s → s ≤ L → f s ≤ u s

theorem suffice (h : Best u q) :
    ∃ L > 0, ∀ f, PriceSeries f → (f ≤ u ↔ Through f u L) := by
  obtain ⟨N,hN,he⟩ := basis h
  refine ⟨N,h.1.trans_le hN,fun f hf =>
    ⟨fun h s _ _ => h s,fun v s => ?_⟩⟩
  rcases eq_zero_or_pos s with rfl|hs
  · simp [hf.zero]
  rcases le_or_gt s N with hl|hl
  · exact v s hs hl
  obtain ⟨t,ht,hu,m,rfl,ha⟩ := he s hl
  exact (hf.add _ _).trans ((Nat.add_le_add (v t ht hu)
    ((hf.mult_le _ _).trans (Nat.mul_le_mul_left _ (v q h.1 hN)))).trans ha)

end FracDenom.Limits
