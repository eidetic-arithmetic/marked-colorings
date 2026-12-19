/- Saturation of overlapping cliques at an integer optimum. -/
import FracDenom.Basic

open Finset

namespace FracDenom
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable (f : FracColoring G)

/-- A supported independent set meets every clique whose size equals the
total weight, whether or not the cliques are disjoint. -/
theorem card_inter_clique_eq_one {K I : Finset V}
    (hK : G.IsClique (K : Set V)) (hf : f.weight = K.card)
    (hI : f.w I ≠ 0) : (I ∩ K).card = 1 := by
  have h1 : (K.card : ℝ) ≤ ∑ J, f.w J * ((J ∩ K).card : ℝ) := by
    rw [← sum_cov]
    calc (K.card : ℝ) = ∑ v ∈ K, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun v _ => f.cover v
  have h2 : ∀ J, 0 ≤ f.w J - f.w J * ((J ∩ K).card : ℝ) :=
    fun J => sub_nonneg.2 (term_le f hK J)
  have h3 : ∑ J, (f.w J - f.w J * ((J ∩ K).card : ℝ)) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]; unfold FracColoring.weight at hf; linarith
    · exact Finset.sum_nonneg fun J _ => h2 J
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun J _ => h2 J).1 h3 I (Finset.mem_univ _)
  have h : f.w I * (1 - ((I ∩ K).card : ℝ)) = 0 := by
    rw [mul_sub, mul_one]; exact h4
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h hI
  · have : ((I ∩ K).card : ℝ) = 1 := by linarith
    exact_mod_cast this

/-- The two exceptional vertices of overlapping saturated cliques have
identical indicators on every supported set. -/
theorem mem_iff_of_shared_clique {K I : Finset V} {x y : V}
    (hx : x ∉ K) (hy : y ∉ K)
    (hKx : G.IsClique (↑(insert x K) : Set V))
    (hKy : G.IsClique (↑(insert y K) : Set V))
    (hf : f.weight = K.card + 1) (hI : f.w I ≠ 0) :
    x ∈ I ↔ y ∈ I := by
  have hsx : f.weight = (insert x K).card := by
    rw [Finset.card_insert_of_notMem hx]; push_cast; exact hf
  have hsy : f.weight = (insert y K).card := by
    rw [Finset.card_insert_of_notMem hy]; push_cast; exact hf
  have ex := card_inter_clique_eq_one f hKx hsx hI
  have ey := card_inter_clique_eq_one f hKy hsy hI
  have step := fun (z : V) (hz : z ∉ K) =>
    show (I ∩ insert z K).card = (I ∩ K).card + if z ∈ I then 1 else 0 from by
      by_cases hm : z ∈ I
      · have he : I ∩ insert z K = insert z (I ∩ K) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
        rw [he, Finset.card_insert_of_notMem (by simp [hz]), ite_eq_left hm]
      · have he : I ∩ insert z K = I ∩ K := by
          ext a; simp only [Finset.mem_inter, Finset.mem_insert]; aesop
        rw [he, ite_eq_right hm, add_zero]
  rw [step x hx] at ex
  rw [step y hy] at ey
  by_cases hxm : x ∈ I <;> by_cases hym : y ∈ I <;> simp_all

/-- A chain of shared cliques synchronizes every root and terminal. -/
theorem chain_sync {n : ℕ} (root : Fin (n+1) → V) (terminal : Fin n → V)
    (core : Fin n → Finset V) (hf : f.weight = 3) {I : Finset V} (hI : f.w I ≠ 0)
    (hc : ∀ i, (core i).card = 2)
    (hleft : ∀ i, root i.castSucc ∉ core i ∧
      G.IsClique (↑(insert (root i.castSucc) (core i)) : Set V))
    (hright : ∀ i, root i.succ ∉ core i ∧
      G.IsClique (↑(insert (root i.succ) (core i)) : Set V))
    (hterm : ∀ i, terminal i ∉ core i ∧
      G.IsClique (↑(insert (terminal i) (core i)) : Set V)) :
    (∀ j, root j ∈ I ↔ root 0 ∈ I) ∧
      ∀ i, terminal i ∈ I ↔ root 0 ∈ I := by
  have hstep : ∀ i : Fin n, root i.succ ∈ I ↔ root i.castSucc ∈ I := by
    intro i
    exact mem_iff_of_shared_clique f (hright i).1 (hleft i).1
      (hright i).2 (hleft i).2 (by rw [hc i]; norm_num [hf]) hI
  have hall : ∀ j, root j ∈ I ↔ root 0 ∈ I := by
    intro j
    induction j using Fin.induction with
    | zero => rfl
    | succ i hi => exact (hstep i).trans hi
  refine ⟨hall, fun i => ?_⟩
  exact (mem_iff_of_shared_clique f (hterm i).1 (hleft i).1
    (hterm i).2 (hleft i).2 (by rw [hc i]; norm_num [hf]) hI).trans (hall i.castSucc)

end FracDenom
