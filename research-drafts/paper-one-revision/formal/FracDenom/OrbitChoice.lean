/-
A winding test agrees on a complete family of windows with membership of one letter.
-/
import FracDenom.OrbitAverage

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}
variable {U : Site p → ListAt p a → Prop} {f : Slot p a ≃ Name p a} {q : Color p}

noncomputable def options (V : Site p → ListAt p a → Prop) (e : Slot p a ≃ Name p a)
    (i : Site p) : Finset (Color p) :=
  open Classical in univ.filter fun y => V i (patch e i (windowAt y))

theorem option_mem {y : Color p} : y ∈ options V e i ↔ V i (patch e i (windowAt y)) := by
  classical
  simp [options]

theorem options_hits (V : Site p → ListAt p a → Prop) (e : Slot p a ≃ Name p a)
    (L : Site p → Color p) :
    hits (options V e) L = follow V (fun i => patch e i (windowAt (L i))) := by
  ext i
  rw [sees,mem_follow,option_mem]

theorem Test.rows (v : Test V) (e : Slot p a ≃ Name p a) : Rows (options V e) := by
  have hs (x y : Color p) (hn : Near x y) {i j : Site p} (hi : Neighbors i j) :
      Disjoint (patch e i (windowAt x)).val (patch e j (windowAt y)).val :=
    patch_disjoint e hi (Rings.disjoint_of_adj hn)
  constructor
  · intro i j hi x hx y hy hn
    exact v.blocked hi (hs x y hn hi) (option_mem.mp hx) (option_mem.mp hy)
  intro L hl
  rw [options_hits]
  exact v.large (fun _ _ hi => hs _ _ (hl hi) hi)

def Chosen (V : Site p → ListAt p a → Prop) (e : Slot p a ≃ Name p a) (q : Color p) :=
  ∀ i y, V i (patch e i (windowAt y)) ↔ q ∈ arc p.m y

def Forced (V : Site p → ListAt p a → Prop) (e : Slot p a ≃ Name p a) (q : Color p) :=
  ∀ i X, V i (patch e i X) ↔ q ∈ X.val

theorem Test.force (v : Test V) (he : ∀ i y, V i (patch e i (windowAt y)) → q ∈ arc p.m y) :
    Chosen V e q := by
  have hh := (v.rows e).force (x := q) fun i y hy => he i y (option_mem.mp hy)
  exact fun i y => option_mem.symm.trans (hh i y)

theorem Test.choose (v : Test V) (hw : wind (read ∘ long V 1 r) (p.q*size p a) ≠ 0) :
    ∃ e q, Chosen V e q := by
  obtain ⟨e,he⟩ := v.shorten hw
  have ht : brief V e r = race (options V e) r := by
    funext z
    rw [brief,race,options_hits]
  rw [ht] at he
  obtain ⟨q,hq⟩ := (v.rows e).common he
  exact ⟨e,q,fun i y => option_mem.symm.trans (hq i y)⟩

end FracDenom.Orbit
