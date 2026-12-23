/-
A common type occurs twice among positions with full dependence.
-/
import FracDenom.MergerConflict

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I}
variable {w a b : X}


theorem common_type (P Q : X → Prop) (hc : 4 ≤ U.card)
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → P x ∨ P y) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ P x ∧ P y ∧ (Q x ↔ Q y) := by
  have hn : (U.filter fun x => ¬P x).card ≤ 1 := by
    rw [card_le_one_iff]
    intro x y hx hy
    obtain ⟨hx,a⟩ := mem_filter.mp hx
    obtain ⟨hy,b⟩ := mem_filter.mp hy
    by_contra he
    exact (h x hx y hy he).elim a b
  have := card_filter_add_card_filter_not (s:=U) P
  obtain ⟨x,y,z,hx,hy,hz,a,b,c⟩ := two_lt_card_iff.mp
    (show 2 < (U.filter P).card by omega)
  obtain ⟨hx,m⟩ := mem_filter.mp hx
  obtain ⟨hy,n⟩ := mem_filter.mp hy
  obtain ⟨hz,r⟩ := mem_filter.mp hz
  by_cases e : Q x ↔ Q y
  · exact ⟨x,hx,y,hy,a,m,n,e⟩
  by_cases g : Q x ↔ Q z
  · exact ⟨x,hx,z,hz,b,m,r,g⟩
  exact ⟨y,hy,z,hz,c,n,r,by grind⟩

end FracDenom.Merger
