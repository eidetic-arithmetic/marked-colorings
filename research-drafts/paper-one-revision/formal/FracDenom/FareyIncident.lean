/-
A persistent pair forces another one at any third letter.
Three contexts suffice for the pigeonhole argument.
-/
import FracDenom.FareyPersistent

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

variable [Fintype V]

theorem triple (m : Width k V) (a b d : V) :
    ∃ R S T, Context k a b R ∧ Context k a b S ∧ Context k a b T ∧
      d ∉ R ∧ d ∉ S ∧ d ∉ T ∧ Nearby R S ∧ Nearby R T ∧ Nearby S T := by
  have hk := m.depth
  obtain ⟨U,hu,ha,hb,hd,_⟩ := m.choose a b d d (k-2) (by omega)
  obtain ⟨x,hx,xa,xb,xd,_⟩ := m.fresh (show U.card ≤ k+2 by omega) a b d d
  obtain ⟨y,hy,ya,yb,yd,yx⟩ := m.fresh (show U.card ≤ k+2 by omega) a b d x
  obtain ⟨z,hz,za,zb,zd,zx⟩ := m.fresh (show (insert y U).card ≤ k+2 by
    have := card_insert_le y U; omega) a b d x
  obtain ⟨zy,hz⟩ : z ≠ y ∧ z ∉ U := by simpa using hz
  have hc (w) (hw : w ∉ U) (wa : w ≠ a) (wb : w ≠ b) :
      Context k a b (insert w U) :=
    ⟨by rw [card_insert_of_notMem hw]; omega,by simp [wa.symm,ha],by simp [wb.symm,hb]⟩
  exact ⟨_,_,_,hc x hx xa xb,hc y hy ya yb,hc z hz za zb,by simp [xd.symm,hd],
    by simp [yd.symm,hd],by simp [zd.symm,hd],⟨_,_,exchange yx.symm hx hy⟩,
    ⟨_,_,exchange zx.symm hx hz⟩,⟨_,_,exchange zy.symm hy hz⟩⟩

theorem Persistent.incident (u : Persistent k c a b) (l : Rule k c) (m : Width k V) (d : V) :
    Persistent k c a d ∨ Persistent k c b d := by
  obtain ⟨R,S,T,r,s,t,hr,hs,ht,h₁,h₂,h₃⟩ := triple m a b d
  have pair {U X} (w : Context k a b U) (v : Context k a b X) (hu : d ∉ U) (hx : d ∉ X)
      (e : Nearby U X) (dw : ¬Diff c a d U) (dv : ¬Diff c a d X) :
      Persistent k c b d := by
    apply l.persist m (show Context k b d U from ⟨w.size,w.right,hu⟩)
      (show Context k b d X from ⟨v.size,v.right,hx⟩) e
    · exact fun h => u w ((not_ne_iff.mp dw).trans h.symm)
    exact fun h => u v ((not_ne_iff.mp dv).trans h.symm)
  have r' : Context k a d R := ⟨r.size,r.left,hr⟩
  have s' : Context k a d S := ⟨s.size,s.left,hs⟩
  have t' : Context k a d T := ⟨t.size,t.left,ht⟩
  by_cases x : Diff c a d R
  · by_cases y : Diff c a d S
    · exact Or.inl (l.persist m r' s' h₁ x y)
    by_cases z : Diff c a d T
    · exact Or.inl (l.persist m r' t' h₂ x z)
    exact Or.inr (pair s t hs ht h₃ y z)
  by_cases y : Diff c a d S
  · by_cases z : Diff c a d T
    · exact Or.inl (l.persist m s' t' h₃ y z)
    exact Or.inr (pair r t hr ht h₂ x z)
  exact Or.inr (pair r s hr hs h₁ x y)

end FracDenom.Farey
