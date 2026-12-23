/-
Prepending a leaf turns an overlap condition at the old
terminals into a distance condition at the new terminals.
The new sites remain separated.
-/
import FracDenom.TableSeed
import FracDenom.TwoLeaf

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Girth Two

variable {V : Type} {G : SimpleGraph V} {x y : V} {a : Bool → V} {g d n s : ℕ}

theorem leaf_wide (hw : (g:ℕ) ≤ G.egirth) (x : V) :
    (g:ℕ) ≤ (leaf G x).egirth := by
  let : Nonempty V := ⟨x⟩
  have hf : Far (G.map (inc V)) g none (some x) := by
    intro w
    obtain ⟨i,hi⟩ := Paste.starts w (by simp)
    simp [inc] at hi
  exact hf.add (Paste.wide_map hw _)

theorem leaf_far (h : G.Connected) (hd : x ≠ y) (hf : Far G g x y) :
    Far (leaf G x) g none (some y) := by
  obtain ⟨u⟩ := h.preconnected x y
  obtain ⟨z,hz,_,_⟩ := u.exists_eq_cons_of_ne hd
  let f : leaf G x →g G := ⟨fun t => t.getD z,by
    rintro (_|i) (_|j) e
    · exact (e.ne rfl).elim
    · obtain rfl := tip.mp e
      exact hz.symm
    · obtain rfl := at_tip.mp e
      exact hz
    exact old.mp e⟩
  intro w
  obtain ⟨t,e,q,rfl⟩ := w.exists_eq_cons_of_ne (by simp)
  have ht : t = some x := by
    cases t with
    | none => exact (e.ne rfl).elim
    | some j => exact congrArg some (tip.mp e).symm
  subst t
  have he := hf (q.map f)
  rw [Walk.length_map] at he
  rw [Walk.length_cons]
  exact he.trans (Nat.le_succ _)

theorem Frame.leaf [Fintype V] (h : Frame G a g d) :
    Frame (Two.leaf G (a false)) (marks none (some (a true))) g (d+1) := by
  have hd : DegLE (G.map (inc V)) d := fun _ => DegLE.map _ h.degree _
  refine ⟨leaf_connected h.connected _,hd.add_edge none (some (a false)),leaf_wide h.girth _,?_⟩
  have hf := leaf_far h.connected (h.inject.ne (by decide : false ≠ true))
    (h.far false true (by decide))
  rintro (_|_) (_|_) e
  · exact (e rfl).elim
  · exact hf
  · exact hf.symm
  · exact (e rfl).elim

theorem support_pair {X : Bool → Palette n s} :
    Supports G a X ↔ PairSets G (a false) (a true) s (X false).val (X true).val := by
  constructor
  · rintro ⟨f,h⟩; exact ⟨f,h false,h true⟩
  rintro ⟨f,hx,hy⟩
  exact ⟨f,by rintro (_|_); exact hx; exact hy⟩

theorem leaf_lists (X Y : Palette n s) :
    PairSets (leaf G x) none (some y) s X.val Y.val ↔
      ∃ Z : Palette n s, Disjoint Z.val X.val ∧ PairSets G x y s Z.val Y.val := by
  constructor
  · rintro ⟨u,hx,hy⟩
    refine ⟨⟨u.colors (some x),u.size _⟩,?_,u.pull some (fun _ _ e => old.mpr e),rfl,hy⟩
    rw [← hx]
    exact u.separate (at_tip.mpr rfl)
  rintro ⟨Z,hz,w,hx,hy⟩
  let C : Option V → Finset (Fin n)
    | none => X.val
    | some i => w.colors i
  refine ⟨⟨C,by rintro (_|i); exact X.property; exact w.size _,?_⟩,rfl,hy⟩
  rintro (_|i) (_|j) e
  · exact (e.ne rfl).elim
  · obtain rfl := tip.mp e
    rw [← hx] at hz; exact hz.symm
  · obtain rfl := at_tip.mp e
    rw [← hx] at hz; exact hz
  exact w.separate (old.mp e)

end FracDenom.Interpolation
