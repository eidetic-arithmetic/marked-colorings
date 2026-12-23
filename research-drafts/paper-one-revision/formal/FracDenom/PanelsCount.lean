/-
Panels with prescribed multiplicities in disjoint alphabets.
-/
import FracDenom.SwitchRowsPermute

open Finset
namespace FracDenom.Panels

open TwoBlock SwitchRows
open scoped Classical
variable {I X K V : Type} {κ : X → K} {m : K → ℕ} {k l : K}
variable {S T U W : Finset X} {R H : I → Finset X} {A B C D : I → X}
variable {i j r s o : I} {x y z : X}

noncomputable def count (κ : X → K) (S : Finset X) (k : K) :=
  (S.filter fun x => κ x = k).card

def Panel (κ : X → K) (m : K → ℕ) (S : Finset X) := ∀ k, count κ S k = m k

def Uniform (κ : X → K) (k : K) (S : Finset X) := ∀ ⦃x⦄, x ∈ S → κ x = k

theorem count_add (κ : X → K) (k : K) (h : Disjoint S T) :
    count κ (S ∪ T) k = count κ S k + count κ T k := by
  rw [count,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset ..) (filter_subset ..) h)]
  rfl

theorem Uniform.same (p : Uniform κ k S) (q : Uniform κ k T) (n : S.card = T.card)
    (l : K) : count κ S l = count κ T l := by
  by_cases y : k = l
  · have g {W} (h : Uniform κ k W) : count κ W l = W.card := by
      rw [count,filter_eq_self.mpr (fun _ w => (h w).trans y)]
    rw [g p,g q,n]
  have g {W} (h : Uniform κ k W) : count κ W l = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨r,w⟩ := mem_filter.mp ha
    exact y ((h r).symm.trans w)
  rw [g p,g q]

theorem Panel.switch (p : Panel κ m (W ∪ S)) (a : Disjoint W S) (b : Disjoint W T)
    (c : Uniform κ k S) (d : Uniform κ k T) (n : S.card = T.card) : Panel κ m (W ∪ T) := by
  intro l
  rw [count_add _ _ b,← c.same d n,← count_add _ _ a,p l]

theorem Panel.exchange (p : Panel κ m S) (h : U ⊆ S) (q : Uniform κ k U)
    (z : Uniform κ k W) (n : U.card = W.card) (d : Disjoint (S \ U) W) :
    Panel κ m ((S \ U) ∪ W) := by
  have p' : Panel κ m ((S \ U) ∪ U) := by rwa [sdiff_union_of_subset h]
  exact p'.switch sdiff_disjoint d q z n

theorem uniform_pair (p : κ x = k) (q : κ y = k) : Uniform κ k {x,y} := by
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl <;> assumption

theorem uniform_image {f : V → X} (h : ∀ v, κ (f v) = k) (W : Finset V) :
    Uniform κ k (W.image f) := by
  intro y hy
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact h v

end FracDenom.Panels
