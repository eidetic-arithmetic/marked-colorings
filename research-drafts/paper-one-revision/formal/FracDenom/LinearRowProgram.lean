/-
Linear count programs, independent of the graph compiler.

The program of `LinearRows.lean` in the general theorem `Base3.exact_of_prog`: the number of
vertices is at most `33 (m + 1) + 6717 |R| (m + 1) (L + 2)`, where `L` is the bit length of
`∑ r, (∑ i |A r i| + |c r|)`.  Paper I had `800000 (|R| + 1) (L + 1) (m + 3)^2`.
-/
import FracDenom.ProgramCost
import FracDenom.LinearRows

open Finset

namespace FracDenom.Base3

open _root_.FracDenom.Count Lin

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

open Classical in
/-- The program. -/
noncomputable def linProg (A : R → Fin m → ℤ) (c : R → ℤ) :
    Prog (EV (LB m R (len A c)) (LG m R (len A c))) :=
  eqProg (eL A c) eR (lcon true) lZ

lemma linProg_cost (A : R → Fin m → ℤ) (c : R → ℤ) : cost (linProg A c) ≤
    33 * (m + 1) + 6717 * (Fintype.card R * (m + 1) * (bitLen A c + 2)) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := eqProg_sizes (eL A c) (eR (L := len A c)) (lcon true) lZ
  have hG : Fintype.card (LG m R (len A c)) =
      Fintype.card R * (2 * ((m + 2) * len A c)) + Fintype.card R * len A c := by
    simp [LG]
  have hB : Fintype.card (LB m R (len A c)) = m + (2 + (Fintype.card R * len A c +
      (Fintype.card R * (2 * ((m + 3) * len A c)) + (Fintype.card R * (2 * ((m + 2) *
        (len A c + 1))) + Fintype.card R * (2 * (len A c + 1)))))) := by
    simp [LB]
  have hE : Fintype.card (EV (LB m R (len A c)) (LG m R (len A c))) =
      Fintype.card (LB m R (len A c)) + 48 * Fintype.card (LG m R (len A c)) := by
    simp only [EV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hc : cost (linProg A c) ≤ 15 + 9 * Fintype.card (LB m R (len A c)) +
      1320 * Fintype.card (LG m R (len A c)) := by
    unfold cost linProg
    rw [hE, h1, h2, h3]; omega
  refine hc.trans ?_
  rw [hB, hG]
  have hl : len A c = bitLen A c + 1 := rfl
  rw [hl]
  generalize Fintype.card R = ρ
  generalize bitLen A c = l
  have e : 15 + 9 * (m + (2 + (ρ * (l + 1) + (ρ * (2 * ((m + 3) * (l + 1))) +
      (ρ * (2 * ((m + 2) * (l + 1 + 1))) + ρ * (2 * (l + 1 + 1))))))) +
      1320 * (ρ * (2 * ((m + 2) * (l + 1))) + ρ * (l + 1)) + (24 * m + 4041 * (ρ * l * m) +
        10740 * (ρ * m) + 6663 * ρ) =
      33 * (m + 1) + 6717 * (ρ * (m + 1) * (l + 2)) := by ring
  omega

/-- Real soundness at arbitrary scale. -/
theorem linProg_sound (A : R → Fin m → ℤ) (c : R → ℤ)
    {s : ℝ} {u : EV (LB m R (len A c)) (LG m R (len A c)) → ℝ}
    (hu : (linProg A c).Sol s u) (r : R) :
    ∑ i, (A r i : ℝ) * u (Sum.inl (lx i)) ≤ c r * s := by
  classical
  obtain ⟨h1, h0, he⟩ := eqProg_sound _ _ _ _ hu.1
  exact rows_sound A c (w := fun b => u (Sum.inl b))
    (fun b => (hu.2 _).1) h1 h0 he (cf_lt A c) r

/-- Integral completeness at every scale, including zero. -/
theorem linProg_complete (A : R → Fin m → ℤ) (c : R → ℤ)
    {s : ℕ} (z : Fin m → ℕ) (hz : ∀ i, z i ≤ s)
    (hA : ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    ∃ u : EV (LB m R (len A c)) (LG m R (len A c)) → ℕ,
      (linProg A c).Sol s u ∧ ∀ i, u (Sum.inl (lx i)) = z i := by
  classical
  obtain ⟨hw, h0, he⟩ := rows_complete A c hz hA
  obtain ⟨u, hu, hub⟩ := eqProg_complete (eL A c) eR (lcon true) lZ (wv A c s z) hw rfl h0 he
  exact ⟨u, hu, fun i => hub _⟩

/-- A sharper estimate for a single row. The constant overhead is absorbed
by the unused slack in the uniform dense estimate. -/
lemma linProg_cost_one (a : Unit → Fin m → ℤ) (d : Unit → ℤ) :
    cost (linProg a d) ≤ 6717 * ((m + 1) * (bitLen a d + 2)) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := eqProg_sizes (eL a d) (eR (L := len a d)) (lcon true) lZ
  have hG : Fintype.card (LG m Unit (len a d)) = (2 * m + 5) * len a d := by
    simp [LG]; ring
  have hB : Fintype.card (LB m Unit (len a d)) = 3 * m + 8 + (4 * m + 13) * len a d := by
    simp [LB]; ring
  have hE : Fintype.card (EV (LB m Unit (len a d)) (LG m Unit (len a d))) =
      Fintype.card (LB m Unit (len a d)) + 48 * Fintype.card (LG m Unit (len a d)) := by
    simp only [EV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hc : cost (linProg a d) ≤ 15 + 9 * Fintype.card (LB m Unit (len a d)) +
      1320 * Fintype.card (LG m Unit (len a d)) := by
    unfold cost linProg
    rw [hE, h1, h2, h3]; omega
  refine hc.trans ?_
  rw [hB, hG, show len a d = bitLen a d + 1 from rfl]
  generalize bitLen a d = L
  nlinarith [Nat.zero_le m, Nat.zero_le L, Nat.zero_le (m * L)]

end FracDenom.Base3
