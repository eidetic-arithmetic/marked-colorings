/-
Finite testing on a face of the fractional coloring polytope. The
generators can all be chosen on the support of the given coloring, with
every vertex coverage that was exactly one still exact.
-/
import FracDenom.ColorRays

open Finset
namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {b s : ℕ}

def FracColoring.TightAt (f : FracColoring G) (v : V) : Prop :=
  ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), f.w I = 1

def IntColoring.TightAt (l : IntColoring G b s) (v : V) : Prop :=
  ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), l.w I = s

open ColorRays in
theorem FracColoring.induction_on_scale (f : FracColoring G) (hw : f.weight = (b+1:ℕ))
    (P : (Finset V → ℝ) → ℝ → Prop) (zero : P (fun _ => 0) 0)
    (step : ∀ k, 0 < k → k ≤ testBound (Fintype.card V) (b+1) →
      ∀ l : IntColoring G (b+1) k, (∀ I, f.w I = 0 → l.w I = 0) →
      (∀ v, f.TightAt v → l.TightAt v) →
      ∀ y a, P y a → ∀ t : ℝ, 0 < t →
        P (fun I => y I + t * (l.w I : ℝ)) (a + t*k)) : P f.w 1 := by
  classical
  let Q (z : Slot V b → ℝ) := P (fun I => z (.inl I)) (z (.inr (.inr none)))
  refine LPBasis.cone_induction small (embed_nonneg f) (embed_balanced f hw) Q zero ?_
  intro m hm hbal _ hbound y hy t ht
  obtain ⟨hc,hw',_⟩ := (balanced_iff _).mp hbal
  let k := m (.inr (.inr none))
  let w (I : Finset V) := m (.inl I)
  have sub (I : Finset V) (h : f.w I = 0) : w I = 0 := hm (.inl I) h
  have htot : ∑ I, w I = (b+1)*k := by exact_mod_cast hw'
  have hv (v : V) :
      ∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), w I = m (.inr (.inl v)) + k := by
    exact_mod_cast hc v
  have hle : k ≤ testBound (Fintype.card V) (b+1) := by
    have h' : k ≤ ∑ j, m j := single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
      (mem_univ (.inr (.inr none) : Slot V b))
    apply h'.trans
    simpa [Row,testBound] using hbound
  let l : IntColoring G (b+1) k :=
    ⟨w,fun I h => by
      by_contra hi
      exact h (sub I (f.indep I hi)),htot,fun v => (hv v).symm ▸ Nat.le_add_left _ _⟩
  have tight (v : V) (h : f.TightAt v) : l.TightAt v := by
    have e := hm (.inr (.inl v)) (sub_eq_zero.mpr h)
    exact (hv v).trans (by rw [e,zero_add])
  rcases Nat.eq_zero_or_pos k with e | hk
  · rw [e,mul_zero] at htot
    have hz (I : Finset V) : w I = 0 := Nat.eq_zero_of_le_zero
      ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ I)).trans_eq htot)
    change P (fun I => y (.inl I) + t * (w I : ℝ)) (y (.inr (.inr none)) + t * (k : ℝ))
    simpa only [hz,e,Nat.cast_zero,mul_zero,add_zero] using! hy
  exact step k hk hle l sub tight _ _ hy t ht

end FracDenom
