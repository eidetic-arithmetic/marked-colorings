/-
The two resulting prices encode a single test on positive input folds.
-/
import FracDenom.DoublingStrict

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

open scoped Classical
variable {P : ℕ → Prop} {f : ℕ → ℕ}
noncomputable def fee (P : ℕ → Prop) (k : ℕ) := if P k then 0 else 1

def Paired (c : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ k, f (2*k+1) = c*(2*k+1)+(c-2)+fee P (k+1) ∧
    f (2*(k+1)) = c*(2*(k+1))+fee P (k+1)

theorem make [Fintype V] [DecidablePred P] (hc : 3 ≤ c) (u : G.Connected)
    (a : ∀ i, 0 < i → LeastFold G i (if P i then (2*c-3)*i else (2*c-3)*i+1)) :
    Paired c P (foldPrice (graph hc G)) := by
  intro k
  have j := a (k+1) (by omega)
  have w : HasFold G (k+1) ((2*c-3)*(k+1)+1) := j.1.pad (by split <;> omega)
  have e : toll c G (k+1) = fee P (k+1) := by
    unfold toll fee
    have b := j.eq
    rw [← foldPrice.le,b]
    split_ifs <;> omega
  rw [← e]
  exact prices hc u w

theorem Paired.zero (a : Paired c P f) (h : 0 < k) :
    f (2*k) = c*(2*k) ↔ P k := by
  cases k with
  | zero => omega
  | succ k => simp [(a k).2,fee]

theorem Paired.original (a : Paired c P f) (hc : 3 ≤ c) (z : f 0 = 0) :
    Floor c f ∧ ∀ s, f s ≤ c*s+(c-1) := by
  have h : ∀ s, c*s ≤ f s ∧ f s ≤ c*s+(c-1) := by
    apply by_pair
    · simp [z]
    · intro k; rw [(a k).1,fee]; split <;> omega
    intro k; rw [(a k).2,fee]; split <;> omega
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem Paired.tight (a : Paired c P f) (hc : 3 ≤ c) (h : 0 < t) :
    f t = c*t ↔ ∃ i, 0 < i ∧ P i ∧ t = 2*i := by
  constructor
  · intro v
    by_cases d : 2 ∣ t
    · obtain ⟨i,rfl⟩ := d
      exact ⟨i,by omega,(a.zero (by omega)).mp v,rfl⟩
    rw [show t = 2*(t/2)+1 by omega,(a _).1] at v
    omega
  rintro ⟨i,e,p,rfl⟩
  exact (a.zero e).mpr p

end FracDenom.Doubling
