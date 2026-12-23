/-
A block division of the selected input letters of a product.
-/
import FracDenom.PanelsPersist
import FracDenom.ControllerNecessary

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]

structure Packing (κ : X → K) (m : K → ℕ) (g : U → K) (v : U → I → X) : Prop where
  inj : ∀ ⦃x y i j⦄, v x i = v y j → x = y ∧ i = j
  key : ∀ x i, κ (v x i) = g x
  freq : ∀ k, Panels.count g univ k = m k

noncomputable def input (v : U → I → X) (d : U → I) :=
  univ.image (fun x => v x (d x))

def col (v : U → I → X) (f : Frame U I) (x : U) (i : I) := v x (f x i)

noncomputable def rows (v : U → I → X) (f : Frame U I) (i : I) := input v (row f i)

theorem rows_eq (v : U → I → X) (f : Frame U I) (i : I) :
    rows v f i = univ.image (fun x => col v f x i) := rfl

theorem mem_input {d : U → I} {q : X} : q ∈ input v d ↔ ∃ x, v x (d x) = q := by
  simp [input]

theorem mem_rows {q : X} : q ∈ rows v f i ↔ ∃ x, col v f x i = q := by
  simp [rows_eq]

theorem Packing.panel (p : Packing κ m g v) (d : U → I) : Panel κ m (input v d) := by
  intro k
  have h : Function.Injective (fun x => v x (d x)) := fun _ _ u => (p.inj u).1
  rw [Panels.count,input,filter_image,card_image_of_injective _ h,← p.freq k]
  simp only [Panels.count,p.key]

theorem Packing.board (p : Packing κ m g v) (f : Frame U I) : Board κ m (rows v f) := by
  refine ⟨fun i => p.panel _,fun i j n => disjoint_left.mpr ?_⟩
  intro q h l
  obtain ⟨x,rfl⟩ := mem_rows.mp h
  obtain ⟨y,w⟩ := mem_rows.mp l
  obtain ⟨rfl,d⟩ := p.inj w
  exact n ((f y).injective d.symm)

theorem Packing.path (p : Packing κ m g v) (f : Frame U I) (x : U) :
    Path κ (g x) (rows v f) (col v f x) :=
  ⟨fun _ => mem_rows.mpr ⟨x,rfl⟩,fun _ => p.key _ _⟩

theorem Packing.at_key (p : Packing κ m g v) (f : Frame U I) (q : g x = k) :
    Path κ k (rows v f) (col v f x) := q ▸ p.path f x

theorem Packing.apart (p : Packing κ m g v) (f : Frame U I) (n : x ≠ y) :
    Apart (col v f x) (col v f y) := fun _ h => n (p.inj h).1

theorem Packing.inj_col (p : Packing κ m g v)
    (h : col v f x i = col v f y j) : x = y ∧ i = j := by
  obtain ⟨e,d⟩ := p.inj h
  subst y
  exact ⟨rfl,(f x).injective d⟩

end FracDenom.Whole
