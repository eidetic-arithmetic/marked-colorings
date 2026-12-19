/-
Independently prescribe both end states. All four corners retain
the signal, including in a palette larger than the minimum.
-/
import FracDenom.LadderFold
import FracDenom.LadderLabels

open Finset
namespace FracDenom.Ladder
open Theta (Port)

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω]
    {D k d a : ℕ} {S : Finset Ω}

theorem independent (p q : State S a) (hs : S.card+a = k)
    (ha : a ≤ D*d) (hk : S.card ≤ (2*D+1)*d) (hn : Fintype.card Ω = 2*k+d) :
    ∃ f : Fold (block D) Ω k, f.colors (corner D 0) = S ∪ p.x ∧
      f.colors (corner D 1) = S ∪ p.y ∧ f.colors (corner D 3) = S ∪ q.x ∧
      f.colors (corner D 2) = S ∪ q.y ∧ ∀ i ≤ 3*D, core f i = S := by
  obtain ⟨g,hg,hg',hstep⟩ := travel p q ha (by omega)
  let X := fun i => S ∪ (g i).x
  let Y := fun i => S ∪ (g i).y
  have inter (i) : X i ∩ Y i = S := by
    apply Subset.antisymm _ (subset_inter subset_union_left subset_union_left)
    intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    by_contra hn
    exact disjoint_left.mp (g i).sep ((mem_union.mp h₁).resolve_left hn)
      ((mem_union.mp h₂).resolve_left hn)
  have he (i) (_ : i ≤ 3*D) : (X i).card = k ∧ (Y i).card = k ∧ k ≤ (X i ∩ Y i).card+D*d := by
    rw [inter]
    unfold X Y
    rw [card_union_of_disjoint (g i).dx.symm,card_union_of_disjoint (g i).dy.symm,(g i).cx,(g i).cy,hs]
    exact ⟨rfl,rfl,by omega⟩
  choose! U V hu using fun i hi => across (g i) (g (i+1)) (hstep i hi) hs hk hn
  obtain ⟨f,hf⟩ := weave X Y U V hn he hu
  have h₀ := hf 0 (Nat.zero_le _)
  have h₁ := hf (3*D) le_rfl
  unfold X Y at h₀ h₁
  rw [hg] at h₀
  rw [hg',show 2*(3*D) = 6*D by omega] at h₁
  refine ⟨f,h₀.1,h₀.2,h₁.1,h₁.2,fun i hi => ?_⟩
  unfold core
  rw [(hf i hi).1,(hf i hi).2,inter]

theorem frame (E : Port → Finset Ω) (hs : S.card+a = k)
    (ha : a ≤ D*d) (hk : S.card ≤ (2*D+1)*d) (hn : Fintype.card Ω = 2*k+d)
    (hc : ∀ p, (E p).card = a) (he : ∀ p, Disjoint (E p) S)
    (hm : ∀ p, Disjoint (E p) (E (mate p))) :
    ∃ f : Fold (block D) Ω k, (∀ p, f.colors (corner D p) = S ∪ E p) ∧
      ∀ i ≤ 3*D, core f i = S := by
  let p : State S a := ⟨E 0,E 1,hc 0,hc 1,he 0,he 1,hm 0⟩
  let q : State S a := ⟨E 3,E 2,hc 3,hc 2,he 3,he 2,hm 3⟩
  obtain ⟨f,h₀,h₁,h₃,h₂,hf⟩ := independent p q hs ha hk hn
  refine ⟨f,?_,hf⟩
  intro j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end FracDenom.Ladder
