/-
The exact effect of one strict Kneser factor at one spare name above an integer slope.
-/
import FracDenom.MedianSmall
import FracDenom.FareyRule
import FracDenom.Reach

open Finset SimpleGraph
namespace FracDenom.Median

open Splice
variable {V Ω : Type} {G : SimpleGraph V} {c n s t : ℕ} {hs : 0 < s}

theorem board [Fintype Ω] [DecidableEq Ω] (h : Frame c G) (hc : 3 ≤ c) (hn : c*s+1 ≤ n)
    (f : Fold (tensor G (Farey.kg n s hs)) Ω t) (ho : Fintype.card Ω = c*t+1) :
    Board c s t G (Farey.listAt f) := by
  refine ⟨hc,hs,by rwa [Fintype.card_fin],ho,h,?_,?_⟩
  · intro v X hx
    rw [Farey.listAt,dite_eq_left hx]
    exact f.size _
  intro v w e X Y hx hy hd
  rw [Farey.listAt,Farey.listAt,dite_eq_left hx,dite_eq_left hy]
  exact f.separate (show (tensor G (Farey.kg n s hs)).Adj (v,⟨X,hx⟩) (w,⟨Y,hy⟩) from ⟨e,hd⟩)

theorem kg_names (n : ℕ) (hs : 0 < s) : HasFold (Farey.kg n s hs) s n :=
  ⟨Fin n,inferInstance,Fintype.card_fin _,⟨⟨fun X => X.val,fun X => X.property,fun _ _ e => e⟩⟩⟩

theorem factor (h : Frame c G) (hg : G.Connected) (hc : 3 ≤ c) (hn : c*s+1 ≤ n) (hs : 0 < s) :
    HasFold (tensor G (Farey.kg n s hs)) t (c*t+1) ↔ HasFold G t (c*t+1) ∨
      s ≤ t ∧ n = c*s+1 ∧ HasFold G (t-s) (c*(t-s)) := by
  classical
  constructor
  · rintro ⟨Ω,i,ho,⟨f⟩⟩
    rcases (board h hc hn f ho).alternative hg with hv|hv
    · exact Or.inl ⟨Ω,i,ho,hv⟩
    rw [Fintype.card_fin] at hv
    exact Or.inr hv
  rintro (ha|⟨ht,rfl,he⟩)
  · exact Splice.fst _ ha
  have hu := (Splice.fst (Farey.kg (c*s+1) s hs) he).add (Splice.snd G (kg_names _ hs))
  rwa [Nat.sub_add_cancel ht,← add_assoc,← mul_add,Nat.sub_add_cancel ht] at hu

end FracDenom.Median
