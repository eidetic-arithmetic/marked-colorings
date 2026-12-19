/-
Centered observations of a matrix of membership events. A symbol unused
in every entry has value zero. Multiplication by k compensates for the
change of physical scale.
-/
import FracDenom.CircleLift
import FracDenom.Cleared

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V W Ω Λ : Type} {F : SimpleGraph V} {p k t : ℕ} [NeZero p]
    [Fintype Ω] [Fintype Λ] [DecidableEq Ω] [DecidableEq Λ]

abbrev Pattern (V : Type) := V × V → Bool

def pattern [DecidableEq W] (a b : V → W) (J : Finset W) : Pattern V :=
  fun ij => decide (a ij.1 ∈ J ∧ b ij.2 ∈ J)

noncomputable def test [DecidableEq W] (a b : V → W) (r : ℕ) (φ : Pattern V → ℝ)
    (J : Finset W) := (r:ℝ)*(φ (pattern a b J) - φ (fun _ => false))

variable [Fintype V] [DecidableEq V] {f : Fold F Ω t}
    {g : Fold (graph p k F) Λ (k*t)} {e : Ω ↪ Λ}

omit [Fintype V] [DecidableEq V] in
lemma pattern_entry {s : ℕ} {H : SimpleGraph W} [DecidableEq W] [Fintype W]
    (f : Fold H Ω s) (a b : V → W) (o : Ω) (i j : V) :
    pattern a b (f.cls o) (i,j) = true ↔ o ∈ f.colors (a i) ∩ f.colors (b j) := by
  simp [pattern]

theorem Matches.data (h : Matches f g e) (o : Ω) :
    pattern id id (f.cls o) = pattern (X p k) (Y p) (g.cls (e o)) := by
  funext ⟨i,j⟩
  rw [Bool.eq_iff_iff,pattern_entry,pattern_entry,h,mem_map']
  rfl

omit [Fintype Ω] in
theorem Matches.empty (h : Matches f g e) {o : Λ} (ho : o ∉ Set.range e) :
    pattern (X p k) (Y p) (g.cls o) = fun _ => false := by
  funext ⟨i,j⟩
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,pattern_entry,h]
  intro ho'
  obtain ⟨z,-,hz⟩ := mem_map.mp ho'
  exact ho ⟨z,hz⟩

theorem Matches.law (h : Matches f g e) (ht : 0 < t) (hs : 0 < k*t) :
    readout (test id id 1) (f.fractional ht).w =
      readout (test (X p k) (Y p) k) (g.fractional hs).w := by
  funext φ
  let u := test (id : V → V) id 1 φ
  let v := test (X (V := V) p k) (Y p) 1 φ
  have hv (A) : test (X (V := V) p k) (Y p) k φ A = k * v A := by simp [v,test]
  have he : ∑ o, u (f.cls o) = ∑ o, v (g.cls o) := by
    refine Fintype.sum_of_injective e e.injective _ _ (fun o ho => ?_) (fun o => ?_)
    · simp [v,test,h.empty ho]
    · simp only [u,v,test,h.data o]
  apply mul_left_cancel₀ (show (t:ℝ) ≠ 0 by positivity)
  unfold readout
  simp only [hv, mul_left_comm _ (k : ℝ), ← Finset.mul_sum]
  rw [f.readout ht u,← mul_assoc,← Nat.cast_mul,g.readout hs v,he]

end FracDenom.Rings
