/-
A proper coloring supplies residue classes for the early slots.
Distance selection uses the ball estimate in the finished graph.
-/
import FracDenom.GirthHost
import FracDenom.GirthFace
import FracDenom.Brooks

open Finset SimpleGraph
namespace FracDenom.Girth

variable {P : Type} [Fintype P] {n p g D h : ℕ} {R : SimpleGraph P}
    {G : SimpleGraph (Point P n)}

theorem color (hd : DegLE R D) (hp : D < p) : R.Colorable p := by
  classical
  let c : P → Fin p := fun _ => ⟨0,by omega⟩
  have aux (U : Finset P) (_ : U ⊆ univ) (hu : U.Nonempty) :
      ∃ w ∈ U, (Brooks.nb R U w).card + ((Brooks.nb R ∅ w).image c).card < p := by
    obtain ⟨w,hw⟩ := hu
    have hs : Brooks.nb R U w ⊆ nbr R w := fun _ h => mem_nbr.mpr (Brooks.mem_nb.mp h).2
    refine ⟨w,hw,?_⟩
    simp only [Brooks.nb,filter_empty,image_empty,card_empty,add_zero]
    exact (card_le_card hs).trans_lt (((card_nbr R w).trans_le (hd w)).trans_lt hp)
  obtain ⟨f,_,hf⟩ := Brooks.extend ∅ c (by simp [Brooks.ProperOn]) univ (by simp) aux
  exact ⟨Coloring.mk f (fun {_ _} he => hf _ (by simp) _ (by simp) he)⟩

theorem distant (hd : DegLE G D) (hn : (D+1)^g < n)
    (x : Point P n) (v : P) : ∃ i : Fin n, Far G (g+1) x (v,i) := by
  obtain ⟨B,hb,hf⟩ := small_ball hd g x
  by_contra! he
  have hm : ∀ i, (v,i) ∈ B := fun i => by_contra (fun hu => he i (hf _ hu))
  have hi : (univ : Finset (Fin n)).card ≤ B.card :=
    card_le_card_of_injOn (Prod.mk v) (fun i _ => hm i) (fun _ _ _ _ e => congrArg Prod.snd e)
  rw [card_univ,Fintype.card_fin] at hi
  exact hn.not_ge (hi.trans hb)

theorem ports (hd : DegLE G D) (hn : h*(D+1)^g ≤ n) (v : P) :
    ∃ S : Finset (Fin n), S.card = h ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Far G (g+1) (v,i) (v,j) := by
  classical
  induction h with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ h ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨S,hs,hf⟩ := ih ((Nat.le_add_right ..).trans hn)
    choose B hb he using fun i : Fin n => small_ball hd g (v,i)
    have hu : (S.biUnion B).card < n := by
      have hpos : 0 < (D+1)^g := by positivity
      apply lt_of_le_of_lt card_biUnion_le
      apply lt_of_le_of_lt (sum_le_sum fun i _ => hb i)
      rw [sum_const,smul_eq_mul,hs]
      omega
    obtain ⟨j,hj⟩ : ∃ j, (v,j) ∉ S.biUnion B := by
      by_contra! h
      have hi : (univ : Finset (Fin n)).card ≤ (S.biUnion B).card :=
        card_le_card_of_injOn (Prod.mk v) (fun i _ => h i) (fun _ _ _ _ e => congrArg Prod.snd e)
      simp only [card_univ,Fintype.card_fin] at hi
      exact hu.not_ge hi
    have hfar (i) (hi : i ∈ S) : Far G (g+1) (v,i) (v,j) :=
      he _ _ (fun h => hj (mem_biUnion.mpr ⟨i,hi,h⟩))
    have hm : j ∉ S := fun h => (hfar j h).ne (Nat.succ_pos _) rfl
    refine ⟨insert j S,by rw [card_insert_of_notMem hm,hs],?_⟩
    intro a ha b hb hn
    rcases mem_insert.mp ha with rfl | h₁ <;> rcases mem_insert.mp hb with rfl | h₂
    · exact (hn rfl).elim
    · exact (hfar _ h₂).symm
    · exact hfar _ h₁
    · exact hf _ h₁ _ h₂ hn

theorem copies_room (hp : 0 < p) (D g h : ℕ) :
    h*(D*limit p + 1)^g ≤ copies p D g h := Nat.le_mul_of_pos_left _ (by positivity)

theorem copies_far (hp : 0 < p) (D g : ℕ) :
    (D*limit p + 1)^g < copies p D g 1 := by
  unfold copies
  rw [one_mul]
  exact lt_mul_of_one_lt_left (by positivity) (by omega)

theorem optimal_host [DecidableEq P] (hp : 2 ≤ p) (hd : DegLE R D)
    (C : R.Coloring (Fin p)) (g : ℕ) (hh : 0 < h) :
    ∃ H : SimpleGraph (Point P (copies p D g h)), Links R p H ∧ DegLE H (D*limit p) ∧
      g ≤ H.egirth ∧
      (∀ v : P, ∃ A : Finset (Fin (copies p D g h)), A.card = h ∧
        ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Far H (g+1) (v,i) (v,j)) ∧
      ∀ S ≤ R, Links S p (restrict H S) ∧
        fracChromaticNumber (restrict H S) = fracChromaticNumber S ∧
        ∀ t b, Demand S t b ↔ Demand (restrict H S) t (b ∘ Prod.fst) := by
  obtain ⟨H,hl,hD,hw,hf⟩ := host hp hd g hh
  have hp' : 0 < p := by omega
  refine ⟨H,hl,hD,hw,ports hD (copies_room hp' ..),fun S e => ?_⟩
  have hi := (hf S e).1
  have hn := copies_pos hp' hh D g
  let c : S.Coloring (Fin p) := Coloring.mk C (fun he => C.valid (e he))
  exact ⟨hi,hi.chi hp' hn c,hi.demand hp' hn c⟩

end FracDenom.Girth
