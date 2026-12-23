/-
The possible increases on a fixed initial interval form a finite set. Splice each of them first.
-/
import FracDenom.SpliceOrder

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}

def Early (L : ℕ) (a : ℕ → ℕ) := ∀ s, L < s → a s = 0

def edits (L : ℕ) (h : ℕ → ℕ) := {a | Early L a ∧ Price (h+a)}

theorem monotone (hf : Price f) : Monotone f := by
  classical
  intro i j e
  obtain ⟨V,k,G,hg⟩ := hf
  obtain ⟨Ω,w,hc,⟨p⟩⟩ := foldPrice.has G j
  obtain ⟨q,-⟩ := Fold.trim (s := i) p.colors (fun _ => e.trans_eq (p.size _).symm)
    (fun _ _ h => p.separate h)
  rw [← hg,← hg]
  exact HasFold.bound ⟨Ω,w,hc,⟨q⟩⟩

theorem finite (L : ℕ) (h : ℕ → ℕ) : (edits L h).Finite := by
  let m (s : ℕ) := if s ≤ L then h (L+1) else 0
  have hv : FiniteChange 0 m := ⟨L+1,fun s hs => ite_eq_right (by omega)⟩
  apply hv.interval.subset
  rintro a ⟨ha,hp⟩
  refine ⟨fun _ => Nat.zero_le _,fun s => ?_⟩
  unfold m
  split
  · rename_i e
    have hl := monotone hp (show s ≤ L+1 by omega)
    simp only [Pi.add_apply,ha _ (Nat.lt_succ_self _)] at hl
    exact (Nat.le_add_left _ _).trans (by simpa using hl)
  · rename_i e
    exact le_of_eq (ha s (by omega))

theorem first_stage (hf : Price f) (hp : 3 ≤ f 1) (he : f ≤ h) (L : ℕ) :
    ∃ B ≥ L, ∀ a ∈ edits L h, ∃ v, Approx f (h+a) L v ∧ ∀ s ≥ B, v s = f s := by
  classical
  let : Fintype (edits L h) := (finite L h).fintype
  have one (a : edits L h) : ∃ v, Approx f (h+a.val) L v := by
    apply splice hf hp a.property.2
    exact fun s => (he s).trans (Nat.le_add_right ..)
  choose v hv using one
  choose p hp' using fun a => (hv a).last
  refine ⟨L + univ.sup p,Nat.le_add_right ..,fun a ha => ?_⟩
  let i : edits L h := ⟨a,ha⟩
  refine ⟨v i,hv i,fun s hs => hp' i _ ?_⟩
  have hl := Finset.le_sup (f := p) (mem_univ i)
  omega

end FracDenom.Transfer
