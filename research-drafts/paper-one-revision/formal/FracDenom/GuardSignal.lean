/-
The target and the control use disjoint alphabets. The three
extra bits select positions, pay rounding errors, and receive
the one spare symbol at their switch.
-/
import FracDenom.GuardRound

open Finset
namespace FracDenom.Guard
open Branch
noncomputable section
open Classical

variable {W X Y : Type} {s d : ℕ}

abbrev Wire (W X : Type) := W ⊕ X ⊕ Fin 3
abbrev Word (W X : Type) := Wire W X → Bool

def target (x : W) : Wire W X := .inl x
def control (x : X) : Wire W X := .inr (.inl x)
def aux (i : Fin 3) : Wire W X := .inr (.inr i)

def active (a : Word W X) := a (aux 0) = true
def extra (a : Word W X) := a (aux 1) = true
def spare (a : Word W X) := a (aux 2) = true

def set (x : W → Bool) (y : X → Bool) (b c e : Bool) : Word W X
  | .inl w => x w
  | .inr (.inl j) => y j
  | .inr (.inr i) => if i = 0 then b else if i = 1 then c else e

def main (σ : Fin s → Word W X) (i : Fin s) (w : W) := σ i (target w)
def side (σ : Fin s → Word W X) (i : Fin s) (x : X) := σ i (control x)

def lift (f : Y → Wire W X) (t : Term Y) : Term (Wire W X) :=
  t.image fun z => (f z.1,z.2)

theorem lift_le (f : Y → Wire W X) (t : Term Y) : (lift f t).card ≤ t.card := card_image_le

theorem lift_hit (f : Y → Wire W X) (t : Term Y) :
    hit (lift f t) = fun a => hit t (a ∘ f) := by
  ext a
  constructor
  · exact fun h x hx => h _ (mem_image.mpr ⟨x,hx,rfl⟩)
  · intro h x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h _ hy

def select (u : Term X) : Term (Wire W X) := insert (aux 0,true) (lift control u)

theorem select_hit (t : Term X) :
    hit (select t : Term (Wire W X)) = fun a => active a ∧ hit t (a ∘ control) := by
  ext a
  have he : hit (select t) a ↔ active a ∧ hit (lift control t) a := by
    simp only [hit,select,active,forall_mem_insert]
  rw [he,lift_hit]

theorem sing (w : Y) (b : Bool) : hit {(w,b)} = fun a => a w = b := by
  ext
  simp [hit]

theorem map_tally (σ : Fin s → Word W X) (t : Term W) :
    tally σ (hit (lift target t)) = tally (main σ) (hit t) := by
  rw [lift_hit]; rfl

theorem same_tally {σ : Fin s → W → Bool} {p : Test W} {τ : Fin s → X → Bool}
    {q : Test X} (h : ∀ i, p (σ i) ↔ q (τ i)) :
    tally σ p = tally τ q := congrArg card (filter_congr fun i _ => h i)

theorem none {σ : Fin s → W → Bool} {p : Test W} (h : ∀ i, ¬ p (σ i)) :
    tally σ p = 0 := by simp [tally,h]

theorem every {σ : Fin s → W → Bool} {p : Test W} (h : ∀ i, p (σ i)) :
    tally σ p = s := by simp [tally,h]

theorem prefix_count (s d : ℕ) : (univ.filter fun i : Fin s => i.val < d).card = min s d := by
  let e : Fin (min s d) ↪ Fin s := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)⟩
  have he : univ.filter (fun i : Fin s => i.val < d) = univ.map e := by
    ext i
    constructor
    · intro h
      have hd := (mem_filter.mp h).2
      exact mem_map.mpr ⟨⟨i.val,by omega⟩,mem_univ _,rfl⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,show j.val < d by omega⟩
  rw [he,card_map,card_univ,Fintype.card_fin]

end
end FracDenom.Guard
