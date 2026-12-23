/-
With five positions no singleton can drop when any two other positions turn together.
-/
import FracDenom.MergerDisjoint

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


theorem Bad.triple (p : Bad U t F f) (hc : U.card = 5)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (a : x ≠ y) (b : x ≠ z) (d : y ≠ z) :
    one F x f + face F f {y,z} = face F f {x,y,z} := by
  let R := (others U y z).erase x
  obtain ⟨hd,hu,hcard⟩ := pair_rest hy hz d
  have he := mem_others.mpr ⟨a,b,hx⟩
  have nr : R.card = 2 := by
    unfold R
    rw [card_erase_of_mem he]
    omega
  have sub : R ⊆ U := fun _ h => (mem_others.mp (mem_erase.mp h).2).2.2
  have hl := p.cost 1 sub (by omega)
  have hp : Disjoint {x,y,z} R := by
    rw [disjoint_insert_left]
    exact ⟨notMem_erase _ _,hd.mono_right (erase_subset ..)⟩
  have hq : {x,y,z} ∪ R = U := by
    rw [insert_union,union_comm {y,z} R,← insert_union,
      show insert x R = others U y z from insert_erase he,union_comm,hu]
  have hs := p.rest_sum f hp hq
  have hv : bill F f U = one F y f + one F z f + bill F f (others U y z) :=
    peel_sum (fun w => one F w f) hy hz d
  have hw : one F x f + bill F f R = bill F f (others U y z) :=
    add_sum_erase _ (fun w => one F w f) he
  obtain ⟨e,g⟩ := p.tight hy hz d
  have hstep := (p.step f (P:={x}) (Q:={y,z}) (by simp [a,b])).1
  rw [singleton_union] at hstep
  unfold one at *
  omega

theorem Bad.rigid (p : Bad U t F f) (hc : U.card = 5)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (a : x ≠ y) (b : x ≠ z) (d : y ≠ z)
    (σ : Equiv.Perm I) : one F x f ≤ one F x (turn f {y,z} σ) := by
  have he := p.triple hc hx hy hz a b d
  have h := (p.turn_bound f (P:={x}) (Q:={y,z}) (by simp [a,b]) σ).1
  rw [singleton_union] at h
  unfold one at *
  omega

end FracDenom.Merger
