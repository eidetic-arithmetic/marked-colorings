/-
All but one of the pairs are occupied. A right entry followed
by a left entry would force two consecutive vacant pairs.
-/
import FracDenom.FareyPairs
import FracDenom.CircleBins

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings

variable {p k i m : ℕ} [NeZero p] {A : Finset (ZMod p)} {a : ZMod p}
    (h : Ratio p k) (hp : 2*k+2 ≤ p)
    (hi : (circle p k).IsIndepSet (A : Set (ZMod p))) (hc : k ≤ A.card+1)

include h hp hi hc

theorem order (ha : a ∈ A) (hm : m < k) (hl : a-m ∈ A)
    (he : i ≤ m) (hr : a-i+k ∈ A) : False := by
  suffices ∀ r j : ℕ, j+r=m → a-j+k ∈ A → False from
    this (m-i) i (by omega) hr
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro j ej hj
    have hu : 2 < r := by
      by_contra! hw
      exact exclude h hi hl hj (by omega) (by omega)
    have hn (u : ℕ) (hu' : j < u) (hv : u ≤ j+2) : ¬Active A k a u := by
      rintro (hx|hx)
      · exact exclude h hi hx hj hu'.le (by omega)
      exact ih (m-u) (by omega) u (by omega) hx
    exact (near h hi ha hc (show j+1 < k by omega) (show j+2 < k by omega) (by omega)).elim
      (hn _ (by omega) (by omega)) (hn _ (by omega) (by omega))

theorem anchor : ∃ z : ZMod p, ∀ a ∈ A, z ∈ arc k a := by
  classical
  rcases A.eq_empty_or_nonempty with e|⟨a,ha⟩
  · exact ⟨0,by simp [e]⟩
  let S := (range k).filter fun i : ℕ => a-i ∈ A
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr h.den,by simpa using ha⟩⟩
  let m := S.max' hs
  have hmax : m ∈ S := max'_mem _ _
  obtain ⟨hm,hl⟩ := mem_filter.mp hmax
  rw [mem_range] at hm
  refine ⟨a-m+(↑(k-1:ℕ) : ZMod p),fun b hb => ?_⟩
  obtain ⟨i,hu,hu'⟩ := locate h hi ha hb
  rcases hu' with rfl|rfl
  · have hj : i ≤ m := le_max' S i (mem_filter.mpr ⟨mem_range.mpr hu,hb⟩)
    refine mem_arc.mpr ⟨k-1-(m-i),by omega,?_⟩
    rw [Nat.cast_sub (by omega : m-i ≤ k-1),Nat.cast_sub hj]
    abel
  have hj : m < i := lt_of_not_ge (fun he => order h hp hi hc ha hm hl he hb)
  refine mem_arc.mpr ⟨i-m-1,by omega,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ i-m),Nat.cast_sub hj.le,Nat.cast_sub h.den]
  abel

end FracDenom.Farey
