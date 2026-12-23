/-
The loss of a pair of constant positions uses either no alignments or all except one cyclic shift.
-/
import FracDenom.ControllerBlank

open Finset SimpleGraph
namespace FracDenom.Controller


open Witness Merger
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I} {w a b : X}


open Majority

omit [Fintype X] in
theorem third_slice (p : System U t F) (f : Frame X I) (P Q : Finset X) :
    Slice (weight (Blocks.cycle (Blocks.cycle (Merger.cube F f P Q)))) := by
  rcases (p.cube f P Q).weights with q|q|q|q
  · obtain ⟨_,_,a,_,_,_,h⟩ := q
    exact .inl ⟨a,h⟩
  · obtain ⟨_,_,a,_,_,_,_,_,h⟩ := q
    exact .inl ⟨a+1,h⟩
  · obtain ⟨_,a,_,_,_,_,_,h,_⟩ := q
    exact .inl ⟨a+1,h⟩
  obtain ⟨a,_,_,i,j,_,h,_⟩ := q
  exact .inr ⟨a,i,j,h⟩

theorem column (p : System U t F) (d : x ≠ y) (a : Fixed F x)
    (b : Fixed F y) (D : Rotor I) (f : Frame X I) :
    Thick (fun z => face F (turn f {y} (D.shift z)) {x,y} < peak F x + peak F y) := by
  rintro ⟨g,hg⟩
  obtain ⟨ρ,e⟩ := match_peak p d (fun _ => a _) (fun _ => b _) (f:=f)
  have eq (σ : Equiv.Perm I) := p.section_sum f (P:={x}) (Q:={y}) (by simp [d]) σ
  simp only [singleton_union] at eq
  have l := eq ρ
  rw [e] at l
  have r := eq (D.shift g)
  rcases third_slice p f {x} {y} with ⟨n,h⟩|⟨n,i,j,h⟩
  · rw [h] at l r
    omega
  obtain ⟨v,hv⟩ := D.unique i j
  refine ⟨v,fun w => ?_⟩
  have s := eq (D.shift w)
  rw [h] at l r s
  rw [hv w] at s
  split at l <;> split at r <;> by_cases hw : w=v <;> simp only [hw,ne_eq,↓reduceIte,not_true_eq_false,iff_false,not_false_eq_true,iff_true] at s ⊢ <;> omega

end FracDenom.Controller
