/-
A winding test agrees on a complete family of windows with membership of one letter.
-/
import FracDenom.ClockAverage

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}

noncomputable def options (V : Site h → ListAt h a → Prop) (e : Slot h a ≃ Name h a)
    (i : Site h) : Finset (Color h) :=
  open Classical in univ.filter fun y => V i (patch e i (windowAt y))

theorem option_mem {y : Color h} : y ∈ options V e i ↔ V i (patch e i (windowAt y)) := by
  classical
  simp [options]

theorem options_hits (V : Site h → ListAt h a → Prop) (e : Slot h a ≃ Name h a)
    (L : Site h → Color h) :
    hits (options V e) L = follow V (fun i => patch e i (windowAt (L i))) := by
  ext i
  rw [sees,mem_follow,option_mem]

theorem Test.rows (v : Test V) (e : Slot h a ≃ Name h a) : Rows (options V e) := by
  have hp := v.wide
  have hs (x y : Color h) (hn : Near x y) (i : Site h) :
      Disjoint (patch e i (windowAt x)).val (patch e (i+h) (windowAt y)).val :=
    patch_disjoint (by omega) e i ((adjacent (by omega : 0 < h-1)).mpr hn)
  constructor
  · intro i x hx y hy hn
    exact v.blocked (hs x y hn i) (option_mem.mp hx) (option_mem.mp hy)
  intro L hl
  rw [options_hits]
  exact v.large (fun i => hs _ _ (hl i) i)

def Chosen (V : Site h → ListAt h a → Prop) (e : Slot h a ≃ Name h a) (q : Color h) :=
  ∀ i y, V i (patch e i (windowAt y)) ↔ q ∈ arc (h-1) y

def Forced (V : Site h → ListAt h a → Prop) (e : Slot h a ≃ Name h a) (q : Color h) :=
  ∀ i X, V i (patch e i X) ↔ q ∈ X.val

theorem Test.force (v : Test V) (he : ∀ i y, V i (patch e i (windowAt y)) → q ∈ arc (h-1) y) :
    Chosen V e q := by
  have hp := v.wide
  have hh := (v.rows e).force (by omega) (by omega) (x := q) fun i y hy => he i y (option_mem.mp hy)
  exact fun i y => option_mem.symm.trans (hh i y)

theorem Test.choose (v : Test V) (hw : wind (read ∘ long V 1 r) (period h*size h a) ≠ 0) :
    ∃ e q, Chosen V e q := by
  obtain ⟨e,he⟩ := v.shorten hw
  have ht : brief V e r = race (options V e) (-(h-1:ℕ):Color h) (-(h-1:ℕ):Color h) 1 2 r := by
    funext z
    rw [brief,race,options_hits]
    rfl
  rw [ht] at he
  obtain ⟨q,hq⟩ := (v.rows e).common (single_step v.wide) (one_solo h) he
  exact ⟨e,q,fun i y => option_mem.symm.trans (hq i y)⟩

end FracDenom.OddPal
