/-
Realize the two overlap bounds by graphs. The strong join has
private vertices P,Q,R,S and edges AP,PB,AQ,QB,PR,RS,SQ.
-/
import FracDenom.HalfStep
import FracDenom.Seam

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k d : ℕ}

theorem short (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    near d A B ↔ ∃ P, apart A P ∧ apart P B := by
  have h₁ := card_union_add_card_inter A.val B.val
  rw [A.property,B.property] at h₁
  unfold near meet
  constructor
  · intro h
    obtain ⟨P,hp,ha,hb⟩ := Theta.bridge (A := A.val) (B := B.val) hn (by omega)
    exact ⟨⟨P,hp⟩,ha,hb⟩
  · rintro ⟨P,ha,hb⟩
    have h₂ := card_le_univ ((A.val ∪ B.val) ∪ P.val)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha,Disjoint.symm hb⟩),
      P.property,hn] at h₂
    omega

theorem three (hn : Fintype.card Ω = 2*k+d) (P Q : State Ω k) :
    meet P Q ≤ d ↔ ∃ R S, apart P R ∧ apart R S ∧ apart S Q := by
  have hh : Ladder.Trip apart 3 P Q ↔ meet P Q ≤ d := by
    simpa [charge,meet] using (criterion (n := 3) hn P Q)
  rw [← hh]
  constructor
  · rintro ⟨f,rfl,rfl,h⟩
    exact ⟨_,_,h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
  · rintro ⟨R,S,hp,hr,hs⟩
    exact Ladder.Trip.cons hp (.cons hr (.cons hs (.nil ..)))

theorem long (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    strong d A B ↔ ∃ P Q R S, apart A P ∧ apart P B ∧ apart A Q ∧ apart Q B ∧
      apart P R ∧ apart R S ∧ apart S Q := by
  have h₁ := card_union_add_card_inter A.val B.val
  rw [A.property,B.property] at h₁
  unfold strong meet
  constructor
  · intro h
    let T := univ \ (A.val ∪ B.val)
    have h₂ := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ B.val))
    rw [card_univ,hn] at h₂
    change T.card + _ = _ at h₂
    have h₃ : k ≤ T.card := by omega
    obtain ⟨P,hP,Q,hQ,hp,hq,hg⟩ := Theta.hubs h₃ h₃ (t := d) (by rw [union_idempotent]; omega)
    obtain ⟨R,S,h₄,h₅,h₆⟩ := (three hn ⟨P,hp⟩ ⟨Q,hq⟩).mp hg
    have ex {U : Finset Ω} (hU : U ⊆ T) : Disjoint A.val U ∧ Disjoint U B.val :=
      ⟨disjoint_left.mpr (fun _ hx hu => (mem_sdiff.mp (hU hu)).2 (mem_union_left _ hx)),
        disjoint_left.mpr (fun _ hu hy => (mem_sdiff.mp (hU hu)).2 (mem_union_right _ hy))⟩
    exact ⟨⟨P,hp⟩,⟨Q,hq⟩,R,S,(ex hP).1,(ex hP).2,(ex hQ).1,(ex hQ).2,h₄,h₅,h₆⟩
  · rintro ⟨P,Q,R,S,hp,hp',hq,hq',h₄,h₅,h₆⟩
    have hj := (three hn P Q).mpr ⟨R,S,h₄,h₅,h₆⟩
    have h₂ := card_union_add_card_inter P.val Q.val
    rw [P.property,Q.property] at h₂
    have h₃ := card_le_univ ((A.val ∪ B.val) ∪ (P.val ∪ Q.val))
    rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨disjoint_union_left.mpr ⟨hp,Disjoint.symm hp'⟩,
       disjoint_union_left.mpr ⟨hq,Disjoint.symm hq'⟩⟩),hn] at h₃
    unfold meet at hj
    omega

theorem free {n : ℕ} (hn : Fintype.card Ω = 2*k+d) (hk : 2*k ≤ 3*d)
    (A B : State Ω k) (h : 4 ≤ n) : Ladder.Trip apart n A B := by
  rw [criterion hn]
  refine le_trans (b := k) ?_ ((show k ≤ 2*d by omega).trans
    (Nat.mul_le_mul_right _ (by omega)))
  unfold charge
  split
  · exact (card_le_card sdiff_subset).trans_eq A.property
  exact meet_le A B

end FracDenom.Halves
