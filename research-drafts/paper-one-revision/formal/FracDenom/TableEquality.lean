/-
Deriving equality at exactly one fold, with no bound needed
on the positive threshold except that it is attainable.
-/
import FracDenom.TableSystem
import FracDenom.TableRigid

open Finset
namespace FracDenom.Interpolation
variable {n t r g d e m l : ℕ} {f : ℕ → ℕ}

def relation (r : ℕ) (X Y : Twice n t) := Apart r X.1 Y.1

theorem duplicate (hw : 2*t < n) (hr : r ≤ t) (hp : 0 < r)
    (x : Palette n t) (X : Bool → Palette n t) :
    (∃ F : Twice n t → Palette n t,
      (True ∧ ∀ i j, relation r i j → Apart r (F i) (F j)) ∧ F ∘ Prod.mk x = X) ↔
    binary Eq X := by
  constructor
  · rintro ⟨F,⟨_,hf⟩,rfl⟩
    exact rigid_double hw hr hp hf x
  intro hh
  obtain ⟨p,he⟩ := transitive x (X false)
  refine ⟨fun y => permute p y.1,⟨trivial,fun _ _ h => permute_apart p hr h⟩,?_⟩
  funext b
  cases b
  · exact he
  exact he.trans hh

def pairs (n t : ℕ) := Fintype.card (Twice n t × Twice n t)

theorem force_equal (h : Rich f t)
    (u : BuiltAt f t g d m (fun _ : Twice (f t) t → Palette (f t) t => True))
    (v : UnitAt f t (g+1) e l (binary (Apart r))) (hr : r ≤ t) (hp : 0 < r) :
    BuiltAt f t g (d+pairs (f t) t*e) (m+pairs (f t) t*l) (binary Eq) := by
  have hn := h.room t
  obtain ⟨x⟩ := palette_nonempty (show t ≤ f t by omega)
  have hw := u.system v (relation r) (fun i => by simp [relation,Apart,hp.ne'])
  have hi : Function.Injective (Prod.mk x : Bool → Twice (f t) t) := fun _ _ e => congrArg Prod.snd e
  unfold pairs
  convert hw.project (fun s => by have := h.room s; omega) hi using 1
  exact funext fun X => propext (duplicate (by omega) hr hp x X).symm

theorem Rich.equality (h : Rich f t) : Viable f t (binary Eq) := by
  obtain ⟨d,a,b,hb⟩ := h.free (Twice (f t) t) t
  obtain ⟨e,A,B,hk⟩ := h.signal
  let k := pairs (f t) t
  refine ⟨d+k*e,a+k*(A*B),max b B,fun g => ?_⟩
  obtain ⟨r,hp,hr,hu⟩ := hk (g+1)
  have hv := force_equal h (d := d) (m := a*b^g) (hb g) hu hr hp
  exact hv.relax le_rfl (merge_size ..)

end FracDenom.Interpolation
