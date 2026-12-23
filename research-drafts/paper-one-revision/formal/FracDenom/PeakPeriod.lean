/-
The only possible asymptotic periods needed for the worst cost come
from the graphs attaining the maximum fractional value.
-/
import FracDenom.WordCut
import FracDenom.Stability

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : I → V} {s d : ℕ}

theorem TightFold.add (hs : TightFold G s) (hd : TightFold G d) : TightFold G (s+d) := by
  obtain ⟨m,⟨A,j,rfl,⟨f⟩⟩,he⟩ := hs
  obtain ⟨n,⟨B,k,rfl,⟨g⟩⟩,he'⟩ := hd
  exact ⟨Fintype.card A+Fintype.card B,⟨_,inferInstance,Fintype.card_sum,⟨f.sum g⟩⟩,
    by rw [Nat.cast_add,Nat.cast_add,he,he',mul_add]⟩

def tightScales (G : SimpleGraph V) : AddSubmonoid ℕ where
  carrier := {n | TightFold G n}
  zero_mem' := ⟨0,⟨Empty,inferInstance,by simp,⟨⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩⟩⟩,
    by simp⟩
  add_mem' := TightFold.add

noncomputable def tightGcd (G : SimpleGraph V) := Nat.setGcd ↑(tightScales G)

theorem tightGcd_pos (G : SimpleGraph V) : 0 < tightGcd G := by
  obtain ⟨d,hd,ht,-⟩ := small_tight_fold G
  exact Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem (show d ∈ tightScales G from ht)) hd

theorem tight_eventually (G : SimpleGraph V) :
    ∃ N, ∀ d ≥ N, tightGcd G ∣ d → TightFold G d := by
  obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge ↑(tightScales G)
  rw [AddSubmonoid.closure_eq] at hN
  exact ⟨N,hN⟩

namespace Corner
noncomputable section
open Classical
variable [Fintype I] [DecidableEq I]

def period (G : SimpleGraph V) (a : V) (b : I → V) :=
  (univ.filter fun u => rate G a b u = peak G a b).lcm fun u => tightGcd (graph G a b u)

theorem period_pos (G : SimpleGraph V) (a : V) (b : I → V) : 0 < period G a b :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => (tightGcd_pos _).ne')

def Common (G : SimpleGraph V) (a : V) (b : I → V) (d : ℕ) :=
  ∀ u, rate G a b u = peak G a b → TightFold (graph G a b u) d

theorem common_iff (G : SimpleGraph V) (a : V) (b : I → V) :
    ∃ N, ∀ d ≥ N, Common G a b d ↔ period G a b ∣ d := by
  choose start hs using fun u => tight_eventually (graph G a b u)
  refine ⟨univ.sup start,fun d hd => ⟨fun hc => ?_,fun hp u hu => ?_⟩⟩
  · refine Finset.lcm_dvd fun u hu => ?_
    exact Nat.setGcd_dvd_of_mem (show d ∈ tightScales (graph G a b u) from hc u (mem_filter.mp hu).2)
  · have ht : tightGcd (graph G a b u) ∣ period G a b :=
      Finset.dvd_lcm (mem_filter.mpr ⟨mem_univ _,hu⟩)
    exact hs u d ((le_sup (f := start) (mem_univ _)).trans hd) (ht.trans hp)

theorem common_size (hc : Common G a b d) :
    ∃ m : ℕ, (m : ℝ) = d * peak G a b ∧
      ∀ u, rate G a b u = peak G a b → HasFold (graph G a b u) d m := by
  obtain ⟨u,hu⟩ := exists_peak G a b
  obtain ⟨m,-,he⟩ := hc u hu
  rw [← show rate G a b u = fracChromaticNumber (graph G a b u) from rfl,hu,mul_comm] at he
  refine ⟨m,he,fun v hv => ?_⟩
  obtain ⟨n,hn,he'⟩ := hc v hv
  have : n = m := by
    change (n : ℝ) = rate G a b v * d at he'
    rw [hv,mul_comm] at he'
    exact_mod_cast he'.trans he.symm
  exact this ▸ hn

end
end Corner
end FracDenom
