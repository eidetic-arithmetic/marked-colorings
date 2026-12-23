/-
If the output changes, all neighboring contexts give one value
on each side. This argument keeps every coordinate moving.
-/
import FracDenom.WindowsPath

open Finset
namespace FracDenom.Windows
open Palettes

variable {I W : Type} {n k : I → ℕ} {a b x y z w : Letter n}
    {R S T : Row n} {c : Row n → W}

theorem Rule.disjoint (l : Rule k c) (r : Ctx k a b R)
    (s : Ctx k a b S) (t : Ctx k a b T) (ab : Sep a b) (d : Diff c a b R)
    (e : Move x y R S) (f : Move z w R T) (h : Sep x z) (g : Sep y w) :
    c (add b S) = c (add b T) := by
  choose U hu hv using fun i => Farey.square (e i) (f i) (h i) (g i)
  have ya : Sep y a := fun i he => (s i).left (he ▸ (e i).used)
  have yb : Sep y b := fun i he => (s i).right (he ▸ (e i).used)
  have wa : Sep w a := fun i he => (t i).left (he ▸ (f i).used)
  have wb : Sep w b := fun i he => (t i).right (he ▸ (f i).used)
  have left (i) : Farey.Run (k i) (a i) (b i) (x i) (y i) (z i) (w i) (R i) (S i) (U i) :=
    ⟨(r i).size,ab i,(r i).left,(r i).right,e i,hu i,(f i).old,(f i).fresh,ya i,yb i,wa i,wb i⟩
  have right (i) : Farey.Run (k i) (a i) (b i) (z i) (w i) (x i) (y i) (R i) (T i) (U i) :=
    ⟨(r i).size,ab i,(r i).left,(r i).right,f i,hv i,(e i).old,(e i).fresh,wa i,wb i,ya i,yb i⟩
  exact (l left d).trans (l right d).symm

theorem Rule.around (l : Rule k c) (m : Wide n k) (r : Ctx k a b R)
    (s : Ctx k a b S) (t : Ctx k a b T) (ab : Sep a b) (d : Diff c a b R)
    (e : Near R S) (f : Near R T) : c (add b S) = c (add b T) := by
  obtain ⟨x,y,e⟩ := e.moves
  obtain ⟨z,w,f⟩ := f.moves
  choose u hu ux uz using fun i => Farey.member (show 3 ≤ (R i).card by
    have := (m i).depth; have := (r i).size; omega) (x i) (z i)
  choose v hv va vb vy vw using fun i => (m i).fresh (show (R i).card ≤ k i+2 by
    have := (r i).size; omega) (a i) (b i) (y i) (w i)
  obtain ⟨U,g⟩ := move (x := u) (y := v) (R := R) hu hv
  have h := g.step r va vb
  exact (l.disjoint r s h ab d e g (Sep.flip ux) (Sep.flip vy)).trans
    (l.disjoint r t h ab d f g (Sep.flip uz) (Sep.flip vw)).symm

variable [Fintype I]

theorem Rule.persist (l : Rule k c) (m : Wide n k) (r : Ctx k a b R)
    (s : Ctx k a b S) (ab : Sep a b) (e : Near R S) (dr : Diff c a b R) (ds : Diff c a b S) :
    Persistent k c a b := by
  let P (U : Row n) := Diff c a b U ∧ ∃ T, Ctx k a b T ∧ Near U T ∧ Diff c a b T
  have hr : P R := ⟨dr,S,s,e,ds⟩
  have step : ∀ ⦃X Y⦄, Ctx k a b X → Ctx k a b Y → Near X Y → P X → P Y := by
    rintro X Y u v d ⟨dx,T,t,f,dt⟩
    refine ⟨?_,X,u,d.flip,dx⟩
    intro he
    exact dt ((l.around m u.flip t.flip v.flip ab.flip dx.flip f d).trans
      (he.trans (l.around m u v t ab dx d f)))
  exact ⟨ab,fun _ t => (path m.room r hr step t).1⟩

theorem Persistent.same (u : Persistent k c a b) (l : Rule k c) (m : Wide n k)
    (r : Ctx k a b R) (s : Ctx k a b S) : c (add b R) = c (add b S) := by
  apply path (P := fun S => c (add b R) = c (add b S)) m.room r rfl _ s
  intro X Y hx hy e he
  obtain ⟨T,t,ht,hu⟩ := bridge (S := Y) m.room hx (fun i => Or.inr (e i))
  exact he.trans (l.around m t hx hy u.1 (u.2 t) ht.flip hu.flip)

end FracDenom.Windows
