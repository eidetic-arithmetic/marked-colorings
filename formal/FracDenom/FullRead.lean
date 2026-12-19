/-
Read the projected distribution on any chosen rows of a product,
with arbitrary additional edges.
-/
import FracDenom.FullTable

open Finset SimpleGraph
namespace FracDenom.Tables
open Palettes Rings

variable {I M R : Type} [Fintype M] [Fintype I] [DecidableEq I] {p k t : ℕ}
    {P : I → Layer p k} {H : SimpleGraph (Palettes.Point P)} (a : M → Palettes.Point P)

def pattern (i : I) (x : Letter (P i)) : Word M := fun j => decide (x ∈ (a j i).val)

def panel (i : I) (b : Word M) := hist (pattern a i) univ b

omit [Fintype M] in
theorem word (i : I) (x : Letter (P i)) : bits a (column ⟨i,x⟩) = pattern a i x := by
  funext j
  exact Bool.eq_iff_iff.mpr (by simp [bits,pattern,shows])

theorem evaluate [CommSemiring R] {w : Finset (Palettes.Point P) → R} {c : I → R}
    (e : Form P w c) (b : Word M) : observe a w b = ∑ i, c i * panel a i b := by
  rw [observed,e,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp only [word,mul_ite,mul_one,mul_zero,← sum_filter]
  simp [panel,hist,mul_comm]

variable [Nonempty I] (h : Ratio p k) (hH : Palettes.graph P ≤ H)
include h hH

theorem read_count (z : Word M → ℕ) :
    Seen H a (k*t) (p*t) z ↔
    ∃ c : I → ℕ, (∀ i, c i ≠ 0 → Enabled H i) ∧ amount P c = k*t ∧
      ∀ b, z b = ∑ i, c i * panel a i b := by
  constructor
  · rintro ⟨Ω,j,l,f,hf,rfl⟩
    obtain ⟨c,hc,hm,he⟩ := (filtered_integer h hH (t := t) f.mult).mp ⟨Ω,j,l,f,hf,rfl⟩
    exact ⟨c,hc,hm,evaluate a he⟩
  · rintro ⟨c,hc,hm,he⟩
    obtain ⟨f,hf⟩ := stack_extension (H := H) hm (fun i e => (hc i e).2)
    exact ⟨_,inferInstance,inferInstance,f,(copies_size ..).trans
      (exact_total c h (fun i e => (hc i e).1) hm),funext fun b => (evaluate a hf b).trans (he b).symm⟩

theorem read_face (z : Word M → ℝ) :
    AtWeight H a ((p:ℝ)/k) z ↔
    ∃ c : I → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i ≠ 0 → Enabled H i) ∧
      (∑ i, c i * (P i).s) = 1 ∧ ∀ b, z b = ∑ i, c i * panel a i b := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨c,⟨hc,ha,he⟩,_⟩ := (filtered_simplex h hH f.w).mp ⟨f,hf,rfl⟩
    exact ⟨c,hc.nonneg,fun i e => ⟨hc.exact _ e,ha i e⟩,hc.norm,evaluate a he⟩
  · rintro ⟨c,hc,ha,hm,he⟩
    have hw : Weights P c := ⟨hc,fun i e => (ha _ e).1,hm⟩
    obtain ⟨f,hf,ef⟩ := hw.realize h.den
    obtain ⟨q,hq,eq⟩ := (filtered_simplex h hH f.w).mpr
      ⟨c,⟨hw,fun i e => (ha i e).2,ef⟩,fun _ d => d.2.2.unique h ef⟩
    exact ⟨q,hq,by rw [eq]; exact funext fun b => (evaluate a ef b).trans (he b).symm⟩

end FracDenom.Tables
