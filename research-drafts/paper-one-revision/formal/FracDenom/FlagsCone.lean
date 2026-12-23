/-
Coning and deletion of letters in a finite set, with coefficients modulo two.
-/
import FracDenom.Defs

open Finset SimpleGraph
namespace FracDenom.Flags

variable {α : Type} [DecidableEq α] {X Y : Finset α} {x y : α}
    {f g : Finset α → ZMod 2} {n : ℕ}

def d (f : Finset α → ZMod 2) (X : Finset α) := ∑ x ∈ X, f (X.erase x)

def cone (x : α) (f : Finset α → ZMod 2) (X : Finset α) : ZMod 2 :=
  if x ∈ X then 0 else f (insert x X)

theorem cancel (a : ZMod 2) : a+a = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem switch (a b : ZMod 2) : a+b+b = a := by rw [add_assoc,cancel,add_zero]

theorem d_empty (f : Finset α → ZMod 2) : d f ∅ = 0 := by simp [d]

theorem d_zero : d (fun _ : Finset α => 0) = (fun _ => 0) := by
  ext X; simp [d]

theorem d_add (f g : Finset α → ZMod 2) : d (f+g) = d f+d g := by
  ext X; simp [d,sum_add_distrib]

theorem cone_add (x : α) (f g : Finset α → ZMod 2) : cone x (f+g) = cone x f+cone x g := by
  ext X; simp [cone]; split <;> simp

theorem d_insert (f : Finset α → ZMod 2) (h : x ∉ X) :
    d f (insert x X) = f X + d (cone x f) X := by
  rw [d,sum_insert h,erase_insert h,d]
  congr 1
  apply sum_congr rfl
  intro y hy
  have e : y ≠ x := fun he => h (he ▸ hy)
  have hn : x ∉ X.erase y := fun hx => h (mem_erase.mp hx).2
  rw [cone,ite_eq_right hn,erase_insert_of_ne (Ne.symm e)]

theorem d_cone (f : Finset α → ZMod 2) (x : α) :
    cone x (d f) = f + d (cone x f) := by
  ext X
  rw [Pi.add_apply,cone]
  by_cases h : x ∈ X
  · rw [ite_eq_left h]
    have he : d (cone x f) X = f X := by
      rw [d,← add_sum_erase _ _ h,cone,ite_eq_right (notMem_erase _ _),insert_erase h]
      rw [sum_eq_zero,add_zero]
      intro y hy
      exact ite_eq_left (mem_erase.mpr ⟨(mem_erase.mp hy).1.symm,h⟩)
    rw [he,cancel]
  rw [ite_eq_right h,d_insert _ h]

theorem twice (f : Finset α → ZMod 2) (X : Finset α) : d (d f) X = 0 := by
  induction X using Finset.induction_on generalizing f with
  | empty => exact d_empty _
  | @insert a S ha ih =>
    rw [d_insert _ ha,d_cone,d_add,Pi.add_apply,ih,add_zero,cancel]

end FracDenom.Flags
