/-
Keep a row of w+1 slots. One overwrite per step suffices,
even when a bag retains only a small part of its parent.
-/
import FracDenom.ShapePlace

open Finset SimpleGraph
namespace FracDenom.Shape
open FracDenom.Tree

abbrev Index (w : ℕ) := Fin (w+1)
abbrev Row (V : Type) (w : ℕ) := Index w → V

variable {V : Type} {w : ℕ} {G : SimpleGraph V}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}

def Covers (A : Finset V) (row : Row V w) := ∀ u ∈ A, ∃ j, row j = u

theorem spare {A : Finset V} {row : Row V w} (h : Covers A row) (a : #A ≤ w) :
    ∃ i, ∀ u ∈ A, ∃ j, j ≠ i ∧ row j = u := by
  choose f hf using fun u : A => h u u.property
  have b : #(univ.image f) < #(univ : Finset (Index w)) :=
    card_image_le.trans_lt (by simp [Index]; omega)
  obtain ⟨i,_,g⟩ := exists_mem_notMem_of_card_lt_card b
  refine ⟨i,fun u e => ⟨f ⟨u,e⟩,fun x => g ?_,hf ⟨u,e⟩⟩⟩
  exact mem_image.mpr ⟨_,mem_univ _,x⟩

def load (v : V) (d : ℕ) (i : Index w) (prev : Row V w) : Row V w :=
  fun j => if d = 0 ∨ j = i then v else prev j

variable [Fintype V] [DecidableEq V]

theorem put (p : Plan G w B rk par r) (v : V) (prev : Row V w)
    (h : rk v ≠ 0 → Covers (B (par v)) prev) :
    ∃ i, Covers (B v) (load v (rk v) i prev) := by
  by_cases e : rk v = 0
  · refine ⟨0,fun u a => ⟨0,?_⟩⟩
    have f : u = v := by
      by_contra t
      have := (p.elim.sub _ (mem_univ _) u a t).2
      omega
    simp [load,e,f]
  have s := (p.next v e).2
  have a : #(X B v) ≤ w := by
    rw [X,card_erase_of_mem (p.elim.mem v (mem_univ _))]
    have := p.elim.size v (mem_univ _)
    omega
  obtain ⟨i,f⟩ := spare (row := prev) (fun u t => h e u (s t)) a
  refine ⟨i,fun u g => ?_⟩
  by_cases b : u = v
  · exact ⟨i,by simp [load,b]⟩
  obtain ⟨j,c,d⟩ := f u (mem_erase.mpr ⟨b,g⟩)
  exact ⟨j,by simp [load,e,c,d]⟩

theorem rows (p : Plan G w B rk par r) (n : ℕ) :
    ∃ (s : V → Row V w) (i : V → Index w), ∀ v, rk v < n →
      Covers (B v) (s v) ∧ s v = load v (rk v) (i v) (s (par v)) := by
  induction n with
  | zero => exact ⟨fun _ _ => r,fun _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨s,i,a⟩ := ih
    have f (v) (g : rk v = n) := put p v (s (par v)) fun e =>
      (a (par v) (g ▸ (p.next v e).1)).1
    choose! j b using f
    let t := fun v => if rk v = n then load v (rk v) (j v) (s (par v)) else s v
    refine ⟨t,fun v => if rk v = n then j v else i v,fun v e => ?_⟩
    have q (k : Index w) : load v (rk v) k (t (par v)) = load v (rk v) k (s (par v)) := by
      by_cases u : rk v = 0
      · ext l
        simp [load,u]
      have d := (p.next v u).1
      simp only [t,ite_eq_right (show rk (par v) ≠ n by omega)]
    rw [q]
    by_cases g : rk v = n
    · simp only [t,ite_eq_left g]
      exact ⟨b v g,trivial⟩
    simp only [t,ite_eq_right g]
    exact a v (by omega)

theorem all_rows (p : Plan G w B rk par r) :
    ∃ (s : V → Row V w) (i : V → Index w), ∀ v,
      Covers (B v) (s v) ∧ s v = load v (rk v) (i v) (s (par v)) := by
  obtain ⟨s,i,f⟩ := rows p (univ : Finset V).card
  exact ⟨s,i,fun v => f _ (p.elim.rk_lt v (mem_univ _))⟩

end FracDenom.Shape
