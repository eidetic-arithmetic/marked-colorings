/-
Two disjoint exchanges from the same context have a common
successor. An additional exchange deals with overlapping pairs.
-/
import FracDenom.FareyRoom

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

theorem square (e : Change x y R S) (f : Change z w R T)
    (h : x ≠ z) (d : y ≠ w) : ∃ U, Change z w S U ∧ Change x y T U := by
  have hy : y ≠ z := fun t => e.fresh (t.symm ▸ f.old)
  have hx : x ≠ w := fun t => f.fresh (t ▸ e.old)
  obtain ⟨U,hu,_⟩ := change ((e.keep _ h.symm hy.symm).mp f.old)
    (show w ∉ S from fun hh => f.fresh ((e.keep _ hx.symm d.symm).mpr hh))
  obtain ⟨Z,hz,_⟩ := change ((f.keep _ h hx).mp e.old)
    (show y ∉ T from fun hh => e.fresh ((f.keep _ hy d).mpr hh))
  have he : U = Z := by
    ext u
    rw [hu.entry,hz.entry,e.entry,f.entry]
    by_cases ht : u = w
    · subst u; simp [hx.symm]
    by_cases he : u = y
    · subst u; simp [hy]
    simp [ht,he,and_left_comm]
  exact ⟨U,hu,he ▸ hz⟩

theorem Rule.disjoint (l : Rule k c) (r : Context k a b R)
    (s : Context k a b S) (t : Context k a b T) (d : Diff c a b R)
    (e : Change x y R S) (f : Change z w R T) (h : x ≠ z) (g : y ≠ w) :
    c (insert b S) = c (insert b T) := by
  obtain ⟨U,hu,hv⟩ := square e f h g
  have ya : y ≠ a := fun he => s.left (he ▸ e.used)
  have yb : y ≠ b := fun he => s.right (he ▸ e.used)
  have wa : w ≠ a := fun he => t.left (he ▸ f.used)
  have wb : w ≠ b := fun he => t.right (he ▸ f.used)
  exact (l (show Run k a b x y z w R S U from
    ⟨r.size,d.ne,r.left,r.right,e,hu,f.old,f.fresh,ya,yb,wa,wb⟩) d).trans
    (l (show Run k a b z w x y R T U from
      ⟨r.size,d.ne,r.left,r.right,f,hv,e.old,e.fresh,wa,wb,ya,yb⟩) d).symm

theorem Rule.around [Fintype V] (l : Rule k c) (m : Width k V) (r : Context k a b R)
    (s : Context k a b S) (t : Context k a b T) (d : Diff c a b R)
    (e : Nearby R S) (f : Nearby R T) : c (insert b S) = c (insert b T) := by
  obtain ⟨x,y,e⟩ := e
  obtain ⟨z,w,f⟩ := f
  have hn := m.depth
  have hc := r.size
  obtain ⟨i,hi,hix,hiz⟩ := member (show 3 ≤ R.card by omega) x z
  obtain ⟨j,hj,hja,hjb,hjy,hjw⟩ := m.fresh (show R.card ≤ k+2 by omega) a b y w
  obtain ⟨U,g,_⟩ := change hi hj
  have u := r.step g hja hjb
  exact (l.disjoint r s u d e g hix.symm hjy.symm).trans
    (l.disjoint r t u d f g hiz.symm hjw.symm).symm

end FracDenom.Farey
