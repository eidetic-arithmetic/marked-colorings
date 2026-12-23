/-
The new columns together cannot cost more than the number of unused names on the diagonal.
-/
import FracDenom.BlocksTwice

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable {L : Finset (Names U I E) → Finset Ω} {r : Equiv.Perm U}

variable [Fintype E]

theorem Law.budget (p : Law t d g e L) (pick : E → U) (hp : ∀ a, e a = g (pick a)) :
    ∑ a, p.value (pick a) ≤ d := by
  let B a := Blocks.twice L (pick a) a
  let Z i := L (univ.image (base (fun _ => i)))
  have hk : ((univ.biUnion Z)ᶜ).card = d :=
    unused p.room (fun _ => p.many.size _) (fun _ _ h => p.many.apart fun _ => h)
  have he : univ.biUnion B ⊆ (univ.biUnion Z)ᶜ := by
    intro o ho
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp ho
    apply mem_compl.mpr
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact p.off (hp a) ha i hi
  have hu := card_le_card he
  rw [hk,card_biUnion (fun a _ b _ h => p.distinct (hp a) (hp b) h)] at hu
  exact (sum_le_sum (fun a _ => p.twice (hp a))).trans hu

def count [DecidableEq K] (g : U → K) (k : K) : ℕ :=
  (univ.filter fun u => g u = k).card

variable [Fintype K] [DecidableEq K]

omit [DecidableEq U] in
theorem sum_count (g : U → K) (v : K → ℕ) :
    ∑ k, count g k * v k = ∑ u, v (g u) := by
  rw [← sum_fiberwise univ g (fun u => v (g u))]
  apply sum_congr rfl
  intro k _
  exact (sum_const_nat (fun u hu => congrArg v (mem_filter.mp hu).2)).symm

theorem Law.cost (p : Law t d g e L) (hg : Function.Surjective g) :
    ∃ v : K → ℕ, (∑ k, count g k * v k) = t ∧ ∑ k, count e k * v k ≤ d := by
  choose f hf using hg
  refine ⟨fun k => p.value (f k),?_,?_⟩
  · rw [sum_count]
    refine Eq.trans ?_ p.sum
    exact sum_congr rfl fun u _ => p.equal (hf _)
  rw [sum_count]
  exact p.budget (fun a => f (e a)) (fun a => (hf _).symm)

end FracDenom.Blocks
