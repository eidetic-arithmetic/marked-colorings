/-
Use every ordering as a name. The position of the first entry
is uniform, and the odd interior positions are independent.
-/
import FracDenom.SpliceShift

open SimpleGraph Finset
namespace FracDenom.Splice

abbrev Orders (N : ℕ) := Equiv.Perm (Fin N)
variable {N l k : ℕ} (x : Tuple l N) (σ : Orders N)

noncomputable def pos := (exists_min_image univ (fun i => σ (x.val i)) univ_nonempty).choose

theorem first (j) : σ (x.val (pos x σ)) ≤ σ (x.val j) :=
  (exists_min_image univ (fun i => σ (x.val i)) univ_nonempty).choose_spec.2 _ (mem_univ j)

theorem unique {i} (hi : ∀ j, σ (x.val i) ≤ σ (x.val j)) : pos x σ = i :=
  x.property.injective (σ.injective ((first x σ i).antisymm (hi _)))

theorem swap (i j) : pos x σ = i →
    pos x (σ * Equiv.swap (x.val i) (x.val j)) = j := by
  intro he
  apply unique
  intro m
  have hm (a) : σ (x.val i) ≤ σ (x.val a) := he ▸ first x σ a
  rw [Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.Perm.mul_apply]
  by_cases h : m = i
  · rw [h,Equiv.swap_apply_left]; exact hm _
  by_cases h' : m = j
  · rw [h',Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne (x.property.injective.ne h) (x.property.injective.ne h')]
  exact hm _

theorem uniform (i j) :
    #{σ : Orders N | pos x σ = i} = #{σ : Orders N | pos x σ = j} := by
  refine card_bij' (fun σ _ => σ * Equiv.swap (x.val i) (x.val j))
    (fun σ _ => σ * Equiv.swap (x.val j) (x.val i)) ?_ ?_ ?_ ?_
  · exact fun σ h => mem_filter.mpr ⟨mem_univ _,swap x σ i j (mem_filter.mp h).2⟩
  · exact fun σ h => mem_filter.mpr ⟨mem_univ _,swap x σ j i (mem_filter.mp h).2⟩
  · intro σ _
    ext
    simp only [Equiv.Perm.mul_apply,Equiv.swap_comm (x.val j) (x.val i),Equiv.swap_apply_self]
  intro σ _
  ext
  simp only [Equiv.Perm.mul_apply,Equiv.swap_comm (x.val j) (x.val i),Equiv.swap_apply_self]

noncomputable def block (l N : ℕ) := Fintype.card (Orders N) / (l+1)

theorem count (x : Tuple l N) (i : Fin (l+1)) :
    Fintype.card (Orders N) = (l+1)*#{σ : Orders N | pos x σ = i} := by
  have ht := card_eq_sum_card_fiberwise (f := pos x) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_univ] at ht
  rw [ht]
  conv_rhs => lhs; rw [← Fintype.card_fin (l+1),← card_univ]
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun j _ => uniform x j i

theorem size (T : Finset (Fin (l+1))) :
    #{σ : Orders N | pos x σ ∈ T} = T.card*block l N := by
  rw [card_eq_sum_card_fiberwise (f := pos x) (t := T)
    (s := {σ : Orders N | pos x σ ∈ T}) (fun _ h => (mem_filter.mp h).2),
    ← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun j hj => ?_
  have he : ({σ : Orders N | pos x σ ∈ T} : Finset (Orders N)).filter (fun σ => pos x σ = j) =
      ({σ : Orders N | pos x σ = j} : Finset (Orders N)) := by
    ext; simp only [mem_filter]; grind
  rw [he,block,count x j,Nat.mul_div_cancel_left _ (Nat.succ_pos l)]

end FracDenom.Splice
