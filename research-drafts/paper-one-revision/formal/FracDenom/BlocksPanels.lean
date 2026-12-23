/-
One finite graph tests every output budget for the specified input alphabets.
-/
import FracDenom.BlocksBudget

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable [DecidableEq K] [Fintype K] [Fintype E]

def Panel (I : Type) (g : U → K) (e : E → K) (A : Finset (Names U I E)) : Prop :=
  ∀ k, (A.filter fun x => owner g e x = k).card = count g k

abbrev Places (I : Type) (g : U → K) (e : E → K) :=
  {A // Panel I g e A}

omit [Fintype I] [Fintype E] [Fintype K] in
theorem Valid.panel {v : U → Names U I E} (h : Valid g e v) :
    Panel I g e (univ.image v) := by
  intro k
  rw [filter_image,card_image_of_injective _ h.inj]
  simp only [h.group,count]

omit [Fintype I] [Fintype E] [Fintype K] [DecidableEq U] [DecidableEq I] [DecidableEq E] in
theorem count_pos (g : U → K) (u : U) : 0 < count g (g u) :=
  card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

variable [Nonempty U]

def test (I : Type) (g : U → K) (e : E → K) : SimpleGraph (Places I g e) where
  Adj X Y := Disjoint X.val Y.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro A h
    have hp := count_pos g (Classical.arbitrary U)
    rw [← A.property] at hp
    obtain ⟨o,ho⟩ := card_pos.mp hp
    exact Finset.disjoint_left.mp h (mem_filter.mp ho).1 (mem_filter.mp ho).1⟩

omit [Fintype K] [DecidableEq I] [DecidableEq U] [DecidableEq E] in
theorem offered (g : U → K) (e : E → K) (k : K) :
    HasFold (test I g e) (count g k) (count (owner (I := I) g e) k) := by
  let B := fun a : Names U I E => owner g e a = k
  refine ⟨{a // B a},inferInstance,Fintype.card_subtype B,⟨⟨fun A => A.val.subtype B,?_,?_⟩⟩⟩
  · intro A
    rw [card_subtype]
    exact A.property k
  intro A T h
  exact Finset.disjoint_left.mpr fun a ha ht =>
    Finset.disjoint_left.mp h (mem_subtype.mp ha) (mem_subtype.mp ht)

omit [Fintype K] [DecidableEq E] [DecidableEq I] [DecidableEq U] [Nonempty U] in
theorem owner_count (I : Type) [Fintype I] (g : U → K) (e : E → K)
    (k : K) :
    count (owner (I := I) g e) k = Fintype.card I * count g k + count e k := by
  unfold count
  rw [card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,card_filter,card_filter]
  simp only [owner,Finset.mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun u _ => ?_) rfl
  exact (sum_const_nat (s := (univ : Finset I)) (m := if g u = k then 1 else 0)
    (fun _ _ => rfl)).trans (by rw [card_univ])

end FracDenom.Blocks
