/-
One period works simultaneously at all positive excesses,
including those with no fractional optimum.
-/
import FracDenom.StretchShort

open SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {t d l j r : ℕ} {a c : ℝ}

def Tight (G : SimpleGraph V) [Fintype G.edgeSet] (t d : ℕ) :=
  ∃ z, Bare G t d z ∧ (Across.size z:ℝ) = fracChromaticNumber (graph G t) * z.1

theorem tight_iff (hl : Two.Loop G l) (ht : Odd t) :
    Tight G t d ↔ (maximum G t d:ℝ) = rho G t*d := by
  obtain ⟨⟨z,hz,he⟩,hm⟩ := attain hl ht d
  have eq (u) (hu : Bare G t d u) :
      (Across.size u:ℝ) = fracChromaticNumber (graph G t)*u.1 ↔
      (Across.size u:ℝ) = rho G t*d := by
    rw [rho,div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr (above hl ht)).ne']
    have hf : (Across.size u:ℝ) = 2*u.1+d := by exact_mod_cast hu.2
    rw [hf]
    constructor <;> intro <;> linarith
  constructor
  · rintro ⟨y,hy,hf⟩
    have hh := hz.limit hl ht
    rw [he] at hh
    refine le_antisymm hh ?_
    rw [← (eq _ hy).mp hf]
    exact_mod_cast hm _ hy
  intro h
  exact ⟨z,hz,(eq z hz).mpr (by rw [he,h])⟩

theorem tight_shift (ha : Law G r a c) (hl : Two.Loop G l)
    (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r)
    (ht : Odd t) (hb : onset r 0 ≤ t) (hd : 0 < d)
    (hj : Even j) (hs : Step G a (j*d)) :
    Tight G (t+j) d ↔ Tight G t d := by
  have hg : small r 0 < t := by
    refine lt_of_lt_of_le ?_ hb
    unfold onset buffer
    have h := small_pos r 0
    exact Nat.lt_add_of_pos_right (by positivity)
  have hu := ht.add_even hj
  rw [tight_iff hl hu,tight_iff hl ht,(ha.formula hl ht hg).1,
    (ha.formula hl hu (hg.trans_le (Nat.le_add_right ..))).1,
    difference ha.slope hl hc hr ht hb hd hj hs,Nat.cast_add]
  constructor <;> intro <;> linarith

theorem uniform (ha : Law G r a c) (hl : Two.Loop G l)
    (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r) :
    ∃ j : ℕ, 0 < j ∧ Even j ∧ j ≤ 2*small r 0 ∧
      ∀ t d, Odd t → onset r 0 ≤ t → 0 < d →
      (maximum G (t+j) d:ℝ) = maximum G t d + a*j*d ∧
      (Tight G (t+j) d ↔ Tight G t d) := by
  obtain ⟨j,hp,hj,hb,hs⟩ := short ha.slope hl hc hr
  refine ⟨j,hp,hj,hb,fun t d ht hu hd => ?_⟩
  have hs' := hs.scale d
  rw [mul_comm] at hs'
  exact ⟨difference ha.slope hl hc hr ht hu hd hj hs',tight_shift ha hl hc hr ht hu hd hj hs'⟩

end FracDenom.Stretch
