/-
Signed faces in a cross polytope. Coordinates start at zero.
-/
import FracDenom.FlagsSum

open Finset SimpleGraph
namespace FracDenom.Flags


abbrev Letter := ℕ × Bool

variable {n m k s r : ℕ} {X Y Z : Finset Letter} {x y z : Letter}
    {L : Finset Letter → Letter} {f g : Finset Letter → ZMod 2}

def flip (x : Letter) : Letter := (x.1,!x.2)

@[simp] theorem flip_flip (x : Letter) : flip (flip x) = x := by simp [flip]

def change : Letter ↪ Letter :=
  ⟨flip,fun x y h => by simpa using congrArg flip h⟩

def bar (X : Finset Letter) := X.map change

@[simp] theorem mem_bar : x ∈ bar X ↔ flip x ∈ X := by
  rw [bar,mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change flip (flip a) ∈ X
    simpa using ha
  exact fun hx => ⟨_,hx,flip_flip x⟩

@[simp] theorem bar_bar (X : Finset Letter) : bar (bar X) = X := by ext; simp

theorem bar_insert (x : Letter) (X : Finset Letter) : bar (insert x X) = insert (flip x) (bar X) :=
  map_insert ..

theorem bar_erase (x : Letter) (X : Finset Letter) : bar (X.erase x) = (bar X).erase (flip x) := by
  ext y
  simp only [mem_bar,mem_erase]
  have he : flip y = x ↔ y = flip x :=
    ⟨fun e => by rw [← e,flip_flip],fun e => by rw [e,flip_flip]⟩
  simp only [ne_eq,he]

structure Face (n : ℕ) (X : Finset Letter) : Prop where
  range : ∀ a ∈ X, a.1 < n
  safe : ∀ a ∈ X, flip a ∉ X

theorem Face.subset (h : Face n X) (e : Y ⊆ X) : Face n Y :=
  ⟨fun a ha => h.range a (e ha),fun a ha hu => h.safe a (e ha) (e hu)⟩

theorem Face.reverse (h : Face n X) : Face n (bar X) :=
  ⟨fun a ha => h.range (flip a) (mem_bar.mp ha),
    fun a ha hu => h.safe (flip a) (mem_bar.mp ha) (mem_bar.mp hu)⟩

theorem Face.different (h : Face n X) (hx : X.Nonempty) : X ≠ bar X := by
  obtain ⟨a,ha⟩ := hx
  exact fun e => h.safe a ha (mem_bar.mp (show a ∈ bar X from e ▸ ha))

theorem Face.single (h : Face n X) (hx : x ∈ X) (hy : y ∈ X) (he : x.1 = y.1) : x = y := by
  have ht := h.safe x hx
  rcases x with ⟨i,_|_⟩ <;> rcases y with ⟨j,_|_⟩ <;> change i = j at he <;> subst j
  · rfl
  · exact (ht hy).elim
  · exact (ht hy).elim
  · rfl

theorem Face.bound (h : Face n X) : X.card ≤ n := by
  have hu : X.image Prod.fst ⊆ Finset.range n := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (h.range x hx)
  have hh := card_le_card hu
  rwa [card_range,card_image_of_injOn (fun _ e _ g => h.single e g)] at hh

end FracDenom.Flags
