/-
The slope is the best unrestricted cut packing. The deficit
from the linear upper bound is nonnegative, decreasing and
eventually constant, including at every intermediate odd length.
-/
import FracDenom.StretchBalance

open SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a c : ℝ} {r t u l : ℕ}

theorem CutRate.unique (h : CutRate G a) (k : CutRate G c) : a = c := by
  suffices s : ∀ α β, CutRate G α → CutRate G β → α ≤ β from
    le_antisymm (s _ _ h k) (s _ _ k h)
  rintro _ _ ⟨_,w,d,hd,hw,he⟩ hb
  exact le_of_mul_le_mul_right (he.symm.trans_le (hb.1 _ _ hw)) (by positivity : (0:ℝ) < d)

variable [Fintype G.edgeSet]

theorem CutRate.lower (h : CutRate G a) (hl : Two.Loop G l) (ht : Odd t) :
    0 ≤ a*t - rho G t := by
  obtain ⟨d,z,hd,hz,he⟩ := (optimum hl ht (Empty.elim : Empty → V)).2
  obtain ⟨w,_,hw,hc⟩ := (hz.read ht).count
  have hp := h.1 _ _ hw
  rw [← hc,he,Nat.cast_mul,← mul_assoc] at hp
  exact sub_nonneg.mpr (le_of_mul_le_mul_right hp (by positivity : (0:ℝ) < d))

theorem CutRate.decrease (h : CutRate G a) (hl : Two.Loop G l)
    (ht : Odd t) (hu : Odd u) (hle : t ≤ u) :
    a*u - rho G u ≤ a*t - rho G t := by
  obtain ⟨v,D,hd,hv,he⟩ := h.2
  let z : Record Empty := (count v,Tables.observe (Empty.elim : Empty → V) (v+reverse v))
  have hz : Frame G Empty.elim (2*D) 0 z := ⟨_,both v,hv.both,rfl⟩
  have hx := gain hl ht hu hle hz
  rw [hz.size,show z.1 = count v by rfl,Nat.cast_sub hle] at hx
  push_cast at hx
  rw [he] at hx
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < D by positivity)
  linarith

theorem CutRate.constant (h : CutRate G a) (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (ht : Odd t) (hu : Odd u) (hb : small r 0 < t) (he : small r 0 < u) :
    a*u - rho G u = a*t - rho G t := by
  obtain ⟨w,hw⟩ := leader hl (period r 0)
  rw [h.unique (cut_rate hl hc hr hw)]
  rcases le_total t u with h|h
  · rw [affine hl hc hr ht hu h hb hw,Nat.cast_sub h]; ring
  rw [affine hl hc hr hu ht h he hw,Nat.cast_sub h]; ring

structure Law (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ) (a c : ℝ) : Prop where
  slope : CutRate G a
  nonneg : 0 ≤ c
  deficit : ∀ t, Odd t → small r 0 < t → a*t-rho G t = c

theorem Law.formula (h : Law G r a c) (hl : Two.Loop G l) (ht : Odd t)
    (hb : small r 0 < t) :
    rho G t = a*t-c ∧ fracChromaticNumber (graph G t) = 2+2/(a*t-c-1) := by
  have hh : rho G t = a*t-c := by linarith [h.deficit _ ht hb]
  exact ⟨hh,by rw [recover hl ht,hh]⟩

theorem Law.sharp (h : Law G r a c) (hl : Two.Loop G l) :
    c = 0 ↔ ∃ t, Odd t ∧ rho G t = a*t := by
  let u := 2*small r 0+1
  have hu : Odd u := ⟨_,rfl⟩
  constructor
  · intro hz; exact ⟨u,hu,by linarith [h.deficit u hu (by unfold u; omega)]⟩
  rintro ⟨t,ht,he⟩
  have hh := ht.add_even (even_two_mul (small r 0))
  have hd := h.slope.decrease hl ht hh (Nat.le_add_right ..)
  rw [h.deficit _ hh (by have := ht.pos; omega),he,sub_self] at hd
  exact le_antisymm hd h.nonneg

theorem law (hl : Two.Loop G l) (hc : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r) :
    ∃ a c : ℝ, Law G r a c ∧ (∃ α : ℚ, (α:ℝ) = a) ∧ (∃ β : ℚ, (β:ℝ) = c) ∧
      ∃ w, Leader G (period r 0) w ∧ (count w:ℝ) = a*period r 0 := by
  obtain ⟨w,hw⟩ := leader hl (period r 0)
  have ha := cut_rate hl hc hr hw
  let t := 2*small r 0+1
  have ht : Odd t := ⟨_,rfl⟩
  have hb : small r 0 < t := by unfold t; omega
  obtain ⟨d,z,hd,_,he⟩ := (optimum hl ht (Empty.elim : Empty → V)).2
  refine ⟨_,_,⟨ha,ha.lower hl ht,fun u hu he' => ha.constant hl hc hr ht hu hb he'⟩,
    ⟨(count w:ℚ)/period r 0,by push_cast; rfl⟩,?_,w,hw,?_⟩
  · refine ⟨(count w:ℚ)/period r 0*t-(Across.size z:ℚ)/d,?_⟩
    push_cast
    rw [he,mul_div_cancel_right₀ _ (by positivity : (d:ℝ) ≠ 0)]
  have hp : (0:ℝ) < period r 0 := by exact_mod_cast period_pos r 0
  rw [div_mul_cancel₀ _ hp.ne']

end FracDenom.Stretch
