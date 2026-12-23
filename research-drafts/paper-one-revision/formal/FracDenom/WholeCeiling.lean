/-
Choose a maximizing position in each alphabet and read the total from the common minimum.
-/
import FracDenom.WholeGlobal

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger

structure Tops (g : U → K) (w : U → ℕ) (r : K → U) : Prop where
  key : ∀ k, g (r k) = k
  top : ∀ x, w x ≤ w (r (g x))

theorem tops (w : U → ℕ) (e : Function.Surjective g) : ∃ r, Tops g w r := by
  have m (k : K) : ∃ x, g x = k ∧ ∀ u, g u = k → w u ≤ w x := by
    obtain ⟨u,h⟩ := e k
    obtain ⟨x,p,q⟩ := exists_max_image (univ.filter fun y => g y = k) w
      ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact ⟨x,(mem_filter.mp p).2,fun a b => q a (mem_filter.mpr ⟨mem_univ _,b⟩)⟩
  choose r h l using m
  exact ⟨r,fun k => (h k),fun x => l _ _ rfl⟩

variable [Fintype K]

omit [Fintype I] in
theorem Packing.total (q : Packing κ m g v) (w : K → ℕ) :
    (∑ k, m k * w k) = ∑ x, w (g x) := by
  rw [← sum_fiberwise univ g (fun x => w (g x))]
  refine sum_congr rfl fun k _ => ?_
  rw [← q.freq k]
  exact (sum_const_nat (fun x hx => congrArg w (mem_filter.mp hx).2)).symm

variable (p : Color I t κ m L) (q : Packing κ m g v)
variable {r : K → U}

include p q in
theorem count_tops (s : Bottom (cube L v) t f)
    (l : Tops g (fun x => one (cube L v) x f) r) :
    (∑ k, m k * one (cube L v) (r k) f) = t ∨
    ((∑ k, m k * one (cube L v) (r k) f) = t+1 ∧
      ∃ x y, g x = g y ∧ one (cube L v) x f < one (cube L v) y f) := by
  rw [q.total (fun k => one (cube L v) (r k) f)]
  by_cases c : ∀ x, one (cube L v) (r (g x)) f = one (cube L v) x f
  · exact .inl ((sum_congr rfl fun x _ => c x).trans s.sum)
  push Not at c
  obtain ⟨x,e⟩ := c
  have h := lt_of_le_of_ne (l.top x) (Ne.symm e)
  have d := gap p q (l.key (g x)) f
  refine .inr ⟨?_,x,_,(l.key _).symm,h⟩
  have z := s.sum
  rw [← add_sum_erase _ _ (mem_univ x)] at z ⊢
  have b : ∀ u ∈ univ.erase x, one (cube L v) (r (g u)) f = one (cube L v) u f := by
    intro u hu
    refine (l.top u).eq_or_lt.elim Eq.symm fun r' => ?_
    exact ((mem_erase.mp hu).1 (sole p q s (l.key _).symm (l.key _).symm r' h)).elim
  rw [sum_congr rfl b]
  omega

end FracDenom.Whole
