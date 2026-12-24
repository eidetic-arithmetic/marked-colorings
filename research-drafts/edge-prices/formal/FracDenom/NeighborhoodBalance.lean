/-
Sizing the split palette to serve equal demands at every vertex.
-/
import FracDenom.NeighborhoodSides
import FracDenom.NeighborhoodCover

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


def length (n s : ℕ) := 2*(n-s)

lemma loss_eq (p : z ≤ s) (l : 2*s ≤ n) :
    z*(n-s-z) + z*(n-s) = (length n s-z)*z := by
  unfold length
  rw [← Nat.mul_add,Nat.mul_comm _ z]
  congr 1
  omega

lemma restore (p : z ≤ s) (l : 2*s ≤ n) :
    ((length n s-z)*s - z*(n-s-z)) + z*(n-z) = length n s*s ∧
    ((length n s-z)*s - z*(n-s)) + z*n = length n s*s := by
  have q : z ≤ n-s := by omega
  have b : z*(n-s) ≤ (length n s-z)*s := by
    rw [Nat.mul_comm z]
    exact Nat.mul_le_mul (by unfold length; omega) p
  have a : z*(n-s-z) ≤ (length n s-z)*s := (Nat.mul_le_mul_left z (Nat.sub_le ..)).trans b
  have f : (length n s-z)*s + z*s = length n s*s := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by unfold length; omega)]
  have g : z*(n-s-z) + z*s = z*(n-z) := by rw [← Nat.mul_add]; congr 1; omega
  have h : z*(n-s) + z*s = z*n := by rw [← Nat.mul_add]; congr 1; omega
  omega

noncomputable def remainingNeed (G : SimpleGraph V) (x y : V) (s n z : ℕ) :=
  loss x y ((length n s-z)*s) (z*(n-s-z)) (z*(n-s)) +
    (fun v => z*leftNeed G x y s n z v) +
    (fun v => z*rightNeed G x y s n v) + shared G x y (s*z)

theorem equalize (ne : x ≠ y) (G : SimpleGraph V) (p : z ≤ s) (l : 2*s ≤ n) :
    remainingNeed G x y s n z = fun _ => length n s*s := by
  funext v
  obtain ⟨a,b⟩ := restore p l
  have w : (length n s-z)*s + z*s = length n s*s := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (by unfold length; omega)]
  by_cases h : v = x
  · subst v
    simp [remainingNeed,loss,leftNeed,rightNeed,side,shared,meet,ne,a]
  by_cases k : v = y
  · subst v
    simp [remainingNeed,loss,leftNeed,rightNeed,side,shared,meet,ne.symm,b]
  by_cases i : G.Adj x v <;> by_cases j : G.Adj y v <;>
    simp [remainingNeed,loss,leftNeed,rightNeed,side,shared,meet,h,k,i,j,Nat.mul_comm s z,w]

end FracDenom.Neighborhood
