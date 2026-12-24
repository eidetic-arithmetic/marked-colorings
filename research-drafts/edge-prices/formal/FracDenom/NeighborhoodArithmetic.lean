/-
Addition and replication of palettes with arbitrary demands and two marked counts.
-/
import FracDenom.NeighborhoodEnvelope
import FracDenom.FirstSeparation

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}


lemma Serves.add {u v : W → ℕ} (h : Serves K u m) (g : Serves K v n) :
    Serves K (u+v) (m+n) := by
  obtain ⟨A,i,F,rfl,p,e⟩ := h
  obtain ⟨B,j,H,rfl,q,b⟩ := g
  refine ⟨A ⊕ B,inferInstance,fun w => (F w).disjSum (H w),Fintype.card_sum,?_,?_⟩
  · intro w
    rw [Pi.add_apply,card_disjSum]
    exact Nat.add_le_add (p _) (q _)
  intro i j k
  rw [Finset.disjoint_left]
  rintro (a | a) hi hj
  · exact disjoint_left.mp (e k) (inl_mem_disjSum.mp hi) (inl_mem_disjSum.mp hj)
  · exact disjoint_left.mp (b k) (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)

theorem Serves.mult {u : W → ℕ} (h : Serves K u m) (t : ℕ) :
    Serves K (fun w => t*u w) (t*m) := by
  induction t with
  | zero =>
    simpa only [zero_mul] using (constant (K := K) (s := 0) (m := 0)).mpr (HasFold.zero K 0)
  | succ t ih =>
    simpa only [Nat.succ_mul,Pi.add_def] using ih.add h

lemma repeat_count (h : pairCount G x y s n z) (t : ℕ) :
    pairCount G x y (t*s) (t*n) (t*z) := by
  induction t with
  | zero =>
    simp only [zero_mul]
    exact Occurs.zero
  | succ t ih =>
    simp only [Nat.succ_mul]
    exact ih.add h

lemma small_count (h : pairCount G x y s n z) : z ≤ s := by
  obtain ⟨Ω,i,j,f,_,e⟩ := h
  exact (e ()).symm.le.trans (f.joint_le _ _)

end FracDenom.Neighborhood
