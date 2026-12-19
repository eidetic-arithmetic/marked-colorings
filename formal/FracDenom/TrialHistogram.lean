/- A finite list of trials realizing arbitrary prescribed category counts,
with unused positions assigned a distinguished category. -/
import FracDenom.Count

open Finset
namespace FracDenom

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Every nonnegative integral histogram of total size s is realized exactly
by a function on Fin s. -/
theorem exists_histogram (s : ℕ) (n : K → ℕ) (hn : ∑ k, n k = s) :
    ∃ f : Fin s → K, ∀ k, (univ.filter fun i => f i = k).card = n k := by
  classical
  have hc : Fintype.card (Σ k : K, Fin (n k)) = s := by simp [hn]
  let e := Fintype.equivOfCardEq (hc.trans (Fintype.card_fin s).symm)
  refine ⟨fun i => (e.symm i).1,fun k => ?_⟩
  let F : Fin (n k) → Fin s := fun i => e ⟨k,i⟩
  have he : (univ.filter fun i : Fin s => (e.symm i).1 = k) = univ.image F := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,F]
    constructor
    · intro hi
      cases hE : e.symm i with
      | mk a j =>
        rw [hE] at hi
        change a = k at hi
        subst a
        exact ⟨j,by rw [← hE]; exact e.apply_symm_apply i⟩
    · rintro ⟨j,rfl⟩
      simp
  rw [he,Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have h := e.injective hij
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

/-- An incomplete histogram may be filled with an unused value; no additional
divisibility condition arises. -/
theorem exists_partial_histogram (s : ℕ) (n : K → ℕ) (hn : ∑ k, n k ≤ s) :
    ∃ f : Fin s → Option K, ∀ k, (univ.filter fun i => f i = some k).card = n k := by
  let m : Option K → ℕ
    | none => s - ∑ k, n k
    | some k => n k
  have hm : ∑ k, m k = s := by
    rw [Fintype.sum_option]
    change s - ∑ k, n k + ∑ k, n k = s
    omega
  obtain ⟨f,hf⟩ := exists_histogram s m hm
  exact ⟨f,fun k => hf (some k)⟩

end FracDenom
