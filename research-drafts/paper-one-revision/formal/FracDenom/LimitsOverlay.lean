/-
Only a periodic triple construction is needed beyond a graph with the rounded price.
-/
import FracDenom.LimitsTriples

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings (roundUp rounded)

variable {n k d : ℕ}
open Tripling (Slot cost Miss Above)


def reserve (n b : ℕ) := (n-6)*b+1

theorem crosses (g : 9 ≤ n) (e : n*b < 3*a) (j : Slot k t) (h : reserve n b ≤ k) :
    b*cost n k t < a*t := by
  have m : b*(n-6)*(3*k-t) < t := by
    have v := Nat.mul_le_mul_left (b*(n-6)) (show 3*k-t ≤ 2 by have := j.2.2; omega)
    unfold reserve at h
    rw [mul_comm b] at v ⊢
    have := j.2.2
    omega
  have w := Nat.mul_le_mul_right t (show n*b+1 ≤ 3*a from e)
  rw [add_mul,one_mul] at w
  suffices 3*(b*cost n k t) < 3*(a*t) by omega
  calc
    _ = b*(n*t+(n-6)*(3*k-t)) := by rw [← j.scale g,mul_left_comm]
    _ = n*b*t+b*(n-6)*(3*k-t) := by ring
    _ < n*b*t+t := Nat.add_lt_add_left m _
    _ ≤ _ := w.trans_eq (mul_assoc ..)

theorem overlay (g : 9 ≤ n) (hb : 0 < b) (e : n*b < 3*a) (hf : Price f)
    (w : Tripling.Tripled n (reserve n b ∣ ·) f) (t : ℕ) :
    max (f t) (roundUp a b t) = lift (misses n) a b t := by
  rcases eq_zero_or_pos t with rfl|ht
  · simp [lift,misses,(series hf).zero]
  have j := Tripling.slot ht
  rw [lift,w j,miss_value n j,Doubling.fee]
  split
  · rename_i hk
    have m := crosses g e j (Nat.le_of_dvd j.pos hk)
    have i : a*t ≤ b*roundUp a b t := (rounded hb).mp le_rfl
    have z := Nat.lt_of_mul_lt_mul_left (m.trans_le i)
    omega
  rfl

theorem overhead {V : Type} [Fintype V] {G : SimpleGraph V}
    (g : 9 ≤ n) (hb : 0 < b) (e : n*b < 3*a) (hc : G.Connected)
    (hd : DegLE G d) (h : ∀ t, foldPrice G t = roundUp a b t) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.Connected ∧ DegLE H (Tripling.limitDegree n + d) ∧
      (∀ t, foldPrice H t = lift (misses n) a b t) ∧
      (Fintype.card W : ℝ) + 1 ≤ Fintype.card V +
        (Tripling.coefficient n : ℝ) * Base3.forcingSize (reserve n b) := by
  classical
  obtain ⟨X,i,F,hf,u,r,s⟩ := Tripling.periodic g (show 0 < reserve n b by unfold reserve; omega)
  obtain ⟨x⟩ := hf.nonempty
  obtain ⟨v⟩ := hc.nonempty
  refine ⟨_,inferInstance,Series.graph F G x v,Series.connected F G x v hf hc,?_,fun t => ?_,?_⟩
  · exact Series.degree (fun z => (u z).trans (Nat.le_add_right ..))
      (fun z => (hd z).trans (Nat.le_add_left ..)) (Nat.add_le_add (u x) (hd v))
  · rw [Series.price,h]
    exact overlay g hb e ⟨_,i,F,fun _ => rfl⟩ r _
  have k : (Fintype.card (Series.Vertex X v) : ℝ) + 1 = Fintype.card X + (Fintype.card V : ℝ) :=
    by exact_mod_cast Series.order (V := X) v
  rw [k,add_comm]
  exact add_le_add_right s _

end FracDenom.Limits
