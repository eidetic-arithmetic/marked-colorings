/-
A common price F across all subsets of [1,L]. The t-th test
pays F(t)+1 at t and F(s)-s at every other fold s.
-/
import FracDenom.CriticalOne

open SimpleGraph Finset
namespace FracDenom.Critical
open Swing
variable {p L s t : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

def budget (p L s : ℕ) := 4*s + (L+1)*base p s
def focus (p L t s : ℕ) := 3*s + (t+1)*(base p s + if s=t then 1 else 0) + (L-t)*base p s

theorem many (h : Price f) (a : ℕ) : Price (fun s => a*f s) := by
  have hh := Price.sum univ (fun _ : Fin a => f) (fun _ _ => h)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hh

theorem standard (hp : 0 < p) (L : ℕ) : Cost (fun s _ => budget p L s) := by
  convert (Cost.free.add Price.one).add (many (backdrop hp).close (L+1)) using 1
  funext s _
  unfold budget
  ring

theorem mark (ht : 0 < t) (hu : t ≤ L) (hp : 2*L < p) :
    Price (fun s => base p s + if s=t then 1 else 0) := by
  have h : Pattern p {t} := by
    refine ⟨by omega,?_,?_⟩
    · rintro s (rfl : s = t)
      rw [Nat.mod_eq_of_lt (show s < p by omega)]
      exact ⟨by omega,by omega,by omega⟩
    intro s hs
    rw [Set.mem_singleton_iff,Set.mem_singleton_iff]; omega
  convert h.cost.close using 1
  funext s
  simp [bill]

theorem component (ht : 0 < t) (hu : t ≤ L) (hp : 2*L < p) :
    Cost (fun s _ => focus p L t s) :=
  (Cost.free.add (many (mark ht hu hp) (t+1))).add
    (many (backdrop (by omega : 0 < p)).close (L-t))

theorem amount (hu : t ≤ L) (p s : ℕ) :
    focus p L t s + s = budget p L s + if s=t then t+1 else 0 := by
  unfold focus budget
  have he : (L+1)*base p s = (t+1)*base p s+(L-t)*base p s := by
    rw [← add_mul,show t+1+(L-t) = L+1 by omega]
  rw [he,mul_add]
  split <;> ring

theorem build (hp : 2*L < p) (he : ∀ t ∈ E, 0 < t ∧ t ≤ L) :
    Builds (budget p L) (budget p L) E := by
  apply assemble (standard (by omega) L)
  intro t ht
  obtain ⟨h₁,h₂⟩ := he t ht
  refine isolate (component h₁ h₂ hp) (by unfold budget; omega) ?_ ?_
  · have := amount h₂ p t
    simp only [ite_true] at this
    omega
  intro s hn
  exact (amount h₂ p s).trans_le (by simp [hn])

end FracDenom.Critical
