/-
All-fold error budgets. Charge k symbols above the minimum ratio for
absolute error kL per comparison and kL failures per written clause.
The same graph also tolerates perturbations of laws and marginal counts.
-/
import FracDenom.ErrorScale
import FracDenom.Capacity
import FracDenom.WordPatch

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Direct
open Sectors
noncomputable section
open Classical
variable {V W C E : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : V} {b : W → V}
    {Y : Sys W C E} {s t L k : ℕ} {x : W → ℝ} {z : W → ℕ} {σ : Fin s → W → Bool}

lemma Image.bounded (h : Image Y x) (s : ℕ) (w : W) : 0 ≤ (s:ℝ)*x w ∧ (s:ℝ)*x w ≤ s := by
  obtain ⟨Ω,j,p,τ,hp,hx⟩ := h
  rw [← hx w]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => hp.nonneg _),?_⟩
  have hm : mass p τ w ≤ 1 := (sum_le_univ_sum_of_nonneg hp.nonneg).trans_eq hp.total
  exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)).trans_eq (mul_one _)

lemma Horizon.mono (h : Horizon Y L G a b) (ht : t ≤ L) : Horizon Y t G a b :=
  { h with
    box := fun i hi hi' => h.box i hi (hi'.trans ht)
    openWord := fun i hi hi' => h.openWord i hi (hi'.trans ht) }

variable [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

structure Tolerates (Y : Sys W C E) (L : ℕ) (G : SimpleGraph V) (a : V) (b : W → V) : Prop where
  exact : Horizon Y L G a b
  clauses : ∀ k, 1 ≤ k → ∀ s (σ : Fin s → W → Bool), LocalError Y σ (k*L) →
    WordOccurs G a b σ (3*s+k)
  laws : ∀ k, 1 ≤ k → ∀ s (σ : Fin s → W → Bool) p, Y.Meets p id →
    variation p σ ≤ (Fintype.card W + 1 : ℝ) * (k*L : ℕ) → WordOccurs G a b σ (3*s+k)
  counts : ∀ k, 1 ≤ k → ∀ (s : ℕ) (x : W → ℝ) (z : W → ℕ), Image Y x → (∀ w, z w ≤ s) →
    ∑ w, |s * x w - z w| ≤ (Fintype.card W + 1 : ℝ) * (k*L : ℕ) → Occurs G a b s (3*s+k) z

lemma Horizon.tolerates
    (h : Horizon Y (errorScale (Fintype.card W) (Fintype.card C) L) G a b) :
    Tolerates Y L G a b := by
  have hm (k) : (Fintype.card W + 1 : ℝ) * (k*L : ℕ) ≤
      (Fintype.card W + 1 : ℝ) * window (Fintype.card W) (Fintype.card C) (k*L) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (window_ge _ _ _)) (by positivity)
  refine ⟨h.mono (errorScale_ge _ _ _),?_,?_,?_⟩
  · intro k hk s σ hc
    exact hc.almost.keeps.repair h (allowance_mul _ _ _ hk)
  · intro k hk s σ p hp hd
    exact (close_law hp (hd.trans (hm k))).repair h (allowance_mul _ _ _ hk)
  · intro k hk s x z hx hz hd
    obtain ⟨t,ht,y,hy,hl,he⟩ := hx.close_counts hz (hd.trans (hm k))
    exact h.augment hy ht (hl.trans (allowance_mul _ _ _ hk)) he

namespace Tolerates

theorem cube (h : Tolerates Y L G a b) (hk : 1 ≤ k) (hx : Image Y x)
    (hz : ∀ w, z w ≤ s) (hd : ∀ w, |s * x w - z w| ≤ (k*L : ℕ)) :
    Occurs G a b s (3*s+k) z := by
  apply h.counts k hk _ _ _ hx hz
  have ht : ∑ w, |s * x w - z w| ≤ (Fintype.card W:ℝ) * (k*L:ℕ) := by
    simpa using sum_le_sum (s := univ) (fun w _ => hd w)
  exact ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem price (h : Tolerates Y L G a b) (hs : 1 ≤ s) (hx : Image Y x)
    (hz : ∀ w, z w ≤ s) (hd : ∀ w, |s * x w - z w| ≤ L) :
    LeastPalette G a b s z (if Attains Y s z then 3*s else 3*s+1) :=
  (h.cube le_rfl hx hz (by simpa using hd)).minimum h.exact.ports.left (h.exact.tight s hs z)

theorem word_price (h : Tolerates Y L G a b) (hs : 1 ≤ s) (hc : LocalError Y σ L) :
    Reading.word.cost G a b σ = if Batch Y σ then 3*s else 3*s+1 :=
  h.exact.word_price hs (h.clauses 1 le_rfl s σ (by simpa using hc))

theorem rounds (h : Tolerates Y L G a b) (hL : 1 ≤ L) : Rounds G a b := by
  refine ⟨h.exact.ports,h.exact.connected,h.exact.triangles,fun f hf s z hz => ?_⟩
  have hx := (h.exact.real (fun w => eventMass f.w {a} {b w})).mp ⟨f,hf,fun _ => rfl⟩
  refine h.cube le_rfl hx (fun w => (hz w).le (hx.bounded s w).1 (hx.bounded s w).2) ?_
  intro w
  rw [one_mul]
  have h' : (1:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hu,hv⟩ := hz w
  rw [abs_le]; constructor <;> linarith

end Tolerates

open Base3 in
/-- A fixed allowance at every fold, with size independent of the
number of comparisons and logarithmic order divided by a double
logarithm in the allowance. -/
theorem tolerate (Y : Sys W C E) (hne : Image Y x) (L : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (u : U) (v : W → U),
      Tolerates Y L H u v ∧ (Fintype.card U : ℝ) ≤
        9506000 * ((Fintype.card W : ℝ)+Fintype.card C+1) + 57024000 * forcingSize L := by
  obtain ⟨j,hj,hL,hb⟩ := radix_errors (Fintype.card W) (Fintype.card C) L
  obtain ⟨U,i,k,H,u,v,hH,hN⟩ := horizon_at Y hne j hj hL
  refine ⟨U,i,k,H,u,v,hH.tolerates,?_⟩
  have hu : (Fintype.card U : ℝ) ≤ 410 + 1390 * Fintype.card W + 99 * Fintype.card C +
      1188000 * (WalshCircuit.DigitBank.r j : ℝ) := by exact_mod_cast hN
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card W),Nat.cast_nonneg (α := ℝ) (Fintype.card C)]

end
end FracDenom.Direct
