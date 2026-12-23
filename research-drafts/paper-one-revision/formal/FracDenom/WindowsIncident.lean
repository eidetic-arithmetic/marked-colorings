/-
A third vector is chosen fresh in every coordinate. One of
the two resulting pairs is persistent.
-/
import FracDenom.WindowsAround

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

variable [Fintype I]

theorem Persistent.incident (u : Persistent k c a b) (l : Rule k c) (m : Wide n k)
    (ax : Sep a x) (bx : Sep b x) : Persistent k c a x ∨ Persistent k c b x := by
  choose R S T r s t hr hs ht h₁ h₂ h₃ using fun i => Farey.triple (m i) (a i) (b i) (x i)
  have pair {U X} (w : Ctx k a b U) (v : Ctx k a b X) (hu : Away x U) (hx : Away x X)
      (e : Near U X) (dw : ¬Diff c a x U) (dv : ¬Diff c a x X) :
      Persistent k c b x := by
    apply l.persist m (show Ctx k b x U from fun i => ⟨(w i).size,(w i).right,hu i⟩)
      (show Ctx k b x X from fun i => ⟨(v i).size,(v i).right,hx i⟩) bx e
    · exact fun h => u.2 w ((not_ne_iff.mp dw).trans h.symm)
    exact fun h => u.2 v ((not_ne_iff.mp dv).trans h.symm)
  have r' : Ctx k a x R := fun i => ⟨(r i).size,(r i).left,hr i⟩
  have s' : Ctx k a x S := fun i => ⟨(s i).size,(s i).left,hs i⟩
  have t' : Ctx k a x T := fun i => ⟨(t i).size,(t i).left,ht i⟩
  by_cases d : Diff c a x R
  · by_cases y : Diff c a x S
    · exact Or.inl (l.persist m r' s' ax h₁ d y)
    by_cases z : Diff c a x T
    · exact Or.inl (l.persist m r' t' ax h₂ d z)
    exact Or.inr (pair s t hs ht h₃ y z)
  by_cases y : Diff c a x S
  · by_cases z : Diff c a x T
    · exact Or.inl (l.persist m s' t' ax h₃ y z)
    exact Or.inr (pair r t hr ht h₂ d z)
  exact Or.inr (pair r s hr hs h₁ d y)

theorem Persistent.meet (u : Persistent k c a b) (l : Rule k c) (m : Wide n k)
    (v : Persistent k c x y) (ax : Sep a x) (ay : Sep a y) (bx : Sep b x) (by' : Sep b y) :
    False := by
  choose U hu ha hb hx hy using fun i => (m i).choose (a i) (b i) (x i) (y i) (k i-2) (by omega)
  have r : Ctx k a b (add x U) := by
    intro i
    have := (m i).depth
    exact ⟨by rw [add,card_insert_of_notMem (hx i),hu]; omega,
      by simp [add,ax i,ha i],by simp [add,bx i,hb i]⟩
  have s : Ctx k a b (add y U) := by
    intro i
    have := (m i).depth
    exact ⟨by rw [add,card_insert_of_notMem (hy i),hu]; omega,
      by simp [add,ay i,ha i],by simp [add,by' i,hb i]⟩
  have t : Ctx k x y (add b U) := by
    intro i
    have := (m i).depth
    exact ⟨by rw [add,card_insert_of_notMem (hb i),hu]; omega,
      by simp [add,bx.flip i,hx i],by simp [add,by'.flip i,hy i]⟩
  have he (z : Letter n) : add z (add b U) = add b (add z U) :=
    funext fun _ => insert_comm ..
  apply v.2 t
  rw [he,he y]
  exact u.same l m r s

end FracDenom.Windows
