/-
Two simultaneous moves implement a change in just one
coordinate, keeping the same tag in both families.
-/
import FracDenom.StarPivot

open Finset
namespace FracDenom.Stars
open Windows

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

theorem middle (m : Room n k) (u : Valid k X) (v : Valid k Y)
    (h : Single q X Y) (e : Little X U) (hq : Has q U) :
    ∃ Z, Valid k Z ∧ Single q Z Y ∧ Windows.Near X Z ∧ Windows.Near U Z := by
  obtain ⟨b,hb,hb',hb''⟩ := e.out m u v
  obtain ⟨a,ha,hx⟩ := h.outside m u
  have step (i : I) : ∃ x Z, Palettes.Change x (b i) (X i) Z ∧ x ∉ Y i ∧
      Farey.Nearby (U i) Z := by
    rcases e i with he|⟨x,y,w⟩
    · obtain ⟨Z,f,_⟩ := Palettes.change (ha i) (hb i)
      exact ⟨_,Z,f,hx i,⟨_,_,he ▸ f⟩⟩
    obtain ⟨Z,f,_⟩ := Palettes.change w.old (hb i)
    refine ⟨_,Z,f,?_,⟨_,_,Farey.fork w f (fun e => hb'' i (e ▸ w.used))⟩⟩
    intro hy
    have he := h.2.2 ⟨i,x⟩ w.old hy
    subst q
    exact w.lost hq
  choose x Z f he hn using step
  exact ⟨Z,valid (show Move x b X Z from f) u,h.step f he hb',
    fun i => ⟨_,_,f i⟩,hn⟩

def Reach (k : I → ℕ) (F G : Row n → Prop) (q : Tag n) (X : Row n) :=
  F X ∧ ∃ Y, Valid k Y ∧ G Y ∧ Single q X Y

theorem Reach.step (m : Room n k) (c : Cross k F G)
    (s : Stable k F) (t : Stable k G) (u : Valid k X)
    (r : Reach k F G q X) (e : Little X U) (hq : Has q U) : Reach k F G q U := by
  obtain ⟨f,Y,v,g,h⟩ := r
  obtain ⟨Z,z,hz,hu,hn⟩ := pivot m u v h e hq
  have gz := travel m c.flip t v u g f h.flip hn hz.2.1
  obtain ⟨W,w,hw,he,he'⟩ := middle m u z hz e hq
  have fw := travel m c s u z f gz hz he hw.1
  exact ⟨travel m c s w z fw gz hw he'.flip hq,Z,z,gz,hu⟩

end FracDenom.Stars
