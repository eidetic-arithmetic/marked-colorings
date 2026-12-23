/-
The exact price for prescribed lists, or equivalently for a prescribed joint count.
-/
import FracDenom.AmplifierBinary
import FracDenom.Synchrony
import FracDenom.CirclePrice

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
open PlanarEmbed Theta
variable {w D : ℕ}
open Rings (roundUp rounded)
variable {s d z m : ℕ} {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem possible (l : Fintype.card Ω = 3*s+d) (hz : z ≤ s) :
    ∃ A B : State Ω s, #(A.val ∩ B.val) = z := by
  obtain ⟨A,-⟩ := contains l (show #(∅ : Finset Ω) ≤ s by simp)
  obtain ⟨C,j⟩ := avoid l (show #A.val ≤ 2*s+d by rw [A.property]; omega)
  have u := complement A C
  rw [disjoint_iff_inter_eq_empty.mp j.symm,card_empty] at u
  obtain ⟨B,h,-⟩ := between (show s-z ≤ dist A C by omega)
  have := complement A B
  exact ⟨A,B,by omega⟩

theorem Rows.named (h : Rows G a b q) (l : Fintype.card Ω = 3*s+d)
    (A B : State Ω s) :
    PairSets G a b s A.val B.val ↔ dist A B ≤ q*d := by
  rw [h Ω s d l]
  constructor
  · rintro ⟨f,ha,hb⟩
    exact ⟨fun i => ⟨_,f.size i⟩,fun _ _ g => f.separate g,Subtype.ext ha,Subtype.ext hb⟩
  rintro ⟨F,u,rfl,rfl⟩
  exact ⟨⟨fun i => (F i).val,fun i => (F i).property,fun _ _ g => u g⟩,rfl,rfl⟩

theorem Rows.count (h : Rows G a b q) (hz : z ≤ s) :
    pairCount G a b s (3*s+d) z ↔ s-z ≤ q*d := by
  have l := Fintype.card_fin (3*s+d)
  obtain ⟨A,B,k⟩ := possible l hz
  have e := (PairSets.iff (G := G) (a := a) (b := b) A.property B.property).symm.trans
    (h.named l A B)
  have := complement A B
  rw [l,k] at e
  rw [e]
  omega

theorem triangle_price (h : ∃ v, TriangleAt G v) (f : Fold G Ω s) :
    3*s ≤ Fintype.card Ω := by
  obtain ⟨v,t⟩ := h
  have l := Fold.triangle_le t f.colors f.separate (s := s) (fun i => (f.size i).ge)
  rw [f.size] at l
  omega

theorem Rows.price (h : Rows G a b q) (ht : ∃ v, TriangleAt G v) (hq : 0 < q) :
    pairCount G a b s m z ↔ z ≤ s ∧ 3*s + roundUp 1 q (s-z) ≤ m := by
  by_cases he : 3*s ≤ m
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le he
    by_cases hz : z ≤ s
    · rw [h.count hz,and_iff_right hz,Nat.add_le_add_iff_left,rounded hq,one_mul]
    refine iff_of_false ?_ (by omega)
    rintro ⟨Ω,i,j,f,_,g⟩
    exact hz ((g ()).symm.trans_le (f.joint_le a b))
  have hf : ¬ pairCount G a b s m z := by
    rintro ⟨Ω,i,j,f,rfl,-⟩
    exact he (triangle_price ht f)
  exact iff_of_false hf (by omega)

theorem Rows.prescribed (h : Rows G a b q) (ht : ∃ v, TriangleAt G v) (hq : 0 < q)
    (A B : State Ω s) :
    PairSets G a b s A.val B.val ↔ 3*s + roundUp 1 q (dist A B) ≤ Fintype.card Ω := by
  have r := complement A B
  rw [PairSets.iff A.property B.property,h.price ht hq,and_iff_right (by omega),
    show s - #(A.val ∩ B.val) = dist A B by omega]

end FracDenom.Amplifier
