/-
The coefficient two and the three spare contributions are simultaneously attainable.
-/
import FracDenom.AmplifierCharge

open Finset
namespace FracDenom.Amplifier

open Excess
variable {Ω : Type} [DecidableEq Ω] {s d x y q t : ℕ}
    {A B C D H P R S T U V W X Y Z : State Ω s}
    {F K L M : Finset Ω}

theorem discard (h : K ⊆ L) (w : #(M \ K) ≤ d) : #(M \ L) ≤ d :=
  (card_le_card (sdiff_subset_sdiff (Subset.refl _) h)).trans w

variable [Fintype Ω] (l : Fintype.card Ω = 3*s+d)
include l

theorem fill (w : dist B Z ≤ dist A B + 3*d) :
    ∃ U R S H P T V, Step A B B Z U R S H P T V := by
  obtain ⟨I,-,vi,hi⟩ := trim (A.val ∩ B.val) d
  obtain ⟨J,-,vj,hj⟩ := trim (Z.val \ B.val) (2*d)
  have i := complement A B
  rw [swap B Z] at w
  change #(Z.val \ B.val) ≤ _ at w
  have k := (card_le_card (sdiff_subset : Z.val \ B.val ⊆ Z.val)).trans_eq Z.property
  have y : #(I ∪ J) ≤ s := (card_union_le I J).trans (by omega)
  obtain ⟨U,u⟩ := contains l y
  obtain ⟨R,S,e⟩ := (fault_iff l A B U).mp (discard (subset_union_left.trans u) hi)
  obtain ⟨H,P,v,m⟩ := route l (Z := Z) (B := B) (U := U) (discard (subset_union_right.trans u) hj)
  obtain ⟨T,V,z⟩ := (fault_iff l H Z U).mp m
  exact ⟨U,R,S,H,P,T,V,e,v,z⟩

theorem twice (A Z : State Ω s) (x : ℕ) :
    dist A Z ≤ 2*x+3*d ↔ ∃ B, dist A B ≤ x ∧
      ∃ U R S H P T V, Step A B B Z U R S H P T V := by
  constructor
  · intro i
    obtain ⟨B,v,h⟩ := between (A := A) (B := Z) (min_le_right x _)
    exact ⟨B,by omega,fill l (by omega)⟩
  rintro ⟨B,m,U,R,S,H,P,T,V,e⟩
  have := charge l e
  omega

theorem double (A Z : State Ω s) (q : ℕ) :
    dist A Z ≤ (2*q+3)*d ↔ ∃ B, dist A B ≤ q*d ∧
      ∃ U R S H P T V, Step A B B Z U R S H P T V := by
  rw [add_mul,mul_assoc,twice l]

end FracDenom.Amplifier
