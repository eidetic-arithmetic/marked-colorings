/-
Two neighboring sensitive contexts force all contexts to
be sensitive. A common neighbor then fixes both values.
-/
import FracDenom.FareySquare

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

omit [DecidableEq V] in
theorem fork (e : Change x y R S) (f : Change x z R T) (h : y ≠ z) : Change y z S T := by
  refine ⟨e.used,?_,f.used,?_,?_⟩
  · intro he
    exact f.fresh (((e.entry _).mp he).resolve_left h.symm).2
  · intro he
    exact e.fresh (((f.entry _).mp he).resolve_left h).2
  intro u hy hz
  simp only [e.entry,f.entry,hy,hz]

variable [Fintype V]

theorem common (m : Width k V) (r : Context k a b R) (e : Nearby R S) :
    ∃ T, Context k a b T ∧ Nearby R T ∧ Nearby S T := by
  obtain ⟨x,y,e⟩ := e
  obtain ⟨z,hz,hza,hzb,hzy,_⟩ := m.fresh (show R.card ≤ k+2 by have := r.size; omega) a b y y
  obtain ⟨T,f,_⟩ := change e.old hz
  exact ⟨T,r.step f hza hzb,⟨_,_,f⟩,⟨_,_,fork e f hzy.symm⟩⟩

theorem Rule.persist (l : Rule k c) (m : Width k V) (r : Context k a b R)
    (s : Context k a b S) (e : Nearby R S) (dr : Diff c a b R) (ds : Diff c a b S) :
    Persistent k c a b := by
  let P (U : Finset V) := Diff c a b U ∧ ∃ T, Context k a b T ∧ Nearby U T ∧ Diff c a b T
  have hr : P R := ⟨dr,S,s,e,ds⟩
  have step : ∀ ⦃X Y⦄, Context k a b X → Context k a b Y → Nearby X Y → P X → P Y := by
    rintro X Y u v d ⟨dx,T,t,f,dt⟩
    refine ⟨?_,X,u,d.flip,dx⟩
    intro he
    exact dt ((l.around m u.flip t.flip v.flip dx.flip f d).trans
      (he.trans (l.around m u v t dx d f)))
  exact fun _ t => (path r hr step t).1

theorem Persistent.same (u : Persistent k c a b) (l : Rule k c) (m : Width k V)
    (r : Context k a b R) (s : Context k a b S) : c (insert b R) = c (insert b S) := by
  apply path (P := fun S => c (insert b R) = c (insert b S)) r rfl _ s
  intro X Y hx hy e he
  obtain ⟨T,t,ht,hu⟩ := common m hx e
  exact he.trans ((l.around m t hx hy (u t) ht.flip hu.flip))

end FracDenom.Farey
