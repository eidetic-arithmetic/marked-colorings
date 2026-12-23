/-
Two consecutive tests read the same input. One extra name suffices on both whenever it does on the input.
-/
import FracDenom.DoublingBuild
import FracDenom.DoublingFloor
import FracDenom.DoublingSize

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}

variable (hc : 3 ≤ c) (u : G.Connected)
include u

theorem odd (k : ℕ) :
    HasFold (graph hc G) (2*k+1) (c*(2*k+1)+(c-2)) ↔
      HasFold G (k+1) ((2*c-3)*(k+1)) := by
  refine ⟨odd_pull hc u,fun h => ?_⟩
  exact descend hc (d:=0) (lift hc (d:=0) h)

theorem even (k : ℕ) :
    HasFold (graph hc G) (2*(k+1)) (c*(2*(k+1))) ↔
      HasFold G (k+1) ((2*c-3)*(k+1)) :=
  ⟨fun h => (odd hc u k).mp (descend hc (d:=0) h),fun h => lift hc (d:=0) h⟩

theorem pair (k : ℕ) :
    (HasFold (graph hc G) (2*k+1) (c*(2*k+1)+(c-2)) ↔
      HasFold (graph hc G) (2*(k+1)) (c*(2*(k+1)))) ∧
    (HasFold (graph hc G) (2*(k+1)) (c*(2*(k+1))) ↔
      HasFold G (k+1) ((2*c-3)*(k+1))) :=
  ⟨(odd hc u k).trans (even hc u k).symm,even hc u k⟩

omit u in
theorem one_of_two {P : Prop} [Decidable P] {n : ℕ} (s : ∀ m, HasFold G k m → n ≤ m)
    (r : HasFold G k n ↔ P) (w : HasFold G k (n+1)) :
    LeastFold G k (n + if P then 0 else 1) := by
  split
  · next h => exact ⟨r.mpr h,s⟩
  refine ⟨w,fun m q => ?_⟩
  have g := s m q
  have : n ≠ m := fun e => ‹¬ P› (r.mp (e.symm ▸ q))
  omega

noncomputable def toll (c : ℕ) (G : SimpleGraph V) (k : ℕ) :=
  if HasFold G k ((2*c-3)*k) then 0 else 1

theorem prices [Fintype V] (h : HasFold G (k+1) ((2*c-3)*(k+1)+1)) :
    foldPrice (graph hc G) (2*k+1) = c*(2*k+1)+(c-2) + toll c G (k+1) ∧
    foldPrice (graph hc G) (2*(k+1)) = c*(2*(k+1)) + toll c G (k+1) :=
  ⟨(one_of_two (fun _ => odd_lower hc u) (odd hc u k) (descend hc (lift hc h))).eq,
   (one_of_two (fun _ => even_lower hc u) (even hc u k) (lift hc h)).eq⟩

end FracDenom.Doubling
