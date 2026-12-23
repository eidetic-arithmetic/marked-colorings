/-
At a frame maximizing the total, raising a low entry must cost a unit at some other position.
-/
import FracDenom.MergerAvoid

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


def Best (F : (X → I) → Finset Ω) (U : Finset X) (f : Frame X I) :=
  ∀ g, bill F g U ≤ bill F f U

def Arrow (F : (X → I) → Finset Ω) (f : Frame X I) (y z : X) :=
  ∃ σ : Equiv.Perm I, one F z (turn f {y} σ) < one F z f

omit [Fintype X] in
theorem Arrow.varies (a : Arrow F f y z) : Varies F z y f := by
  obtain ⟨σ,he⟩ := a
  exact ⟨σ,ne_of_lt he⟩

omit [Fintype X] in
theorem Arrow.different (a : Arrow F f y z) : y ≠ z := by
  rintro rfl
  obtain ⟨σ,h⟩ := a
  unfold one at h
  rw [along] at h
  exact lt_irrefl _ h

theorem System.protect (p : System U t F) (f : Frame X I) (y z : X) :
    ∃ i j, ∀ σ : Equiv.Perm I, σ.symm i ≠ j → one F z f ≤ one F z (turn f {y} σ) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  by_cases e : Arrow F f y z
  · obtain ⟨M,q⟩ := p.profile z
    obtain ⟨i,j,h⟩ := q.forbid p.size (q.used p e.varies) f
    exact ⟨i,j,fun σ hn => (below F z _).trans_eq (h σ hn).symm⟩
  exact ⟨Classical.arbitrary I,Classical.arbitrary I,fun σ _ =>
    le_of_not_gt (fun h => e ⟨σ,h⟩)⟩

omit [Fintype X] in
theorem Best.debit (b : Best F U f) (hx : x ∈ U) (h : one F x f < one F x g) :
    ∃ z ∈ U, one F z g < one F z f := by
  by_contra! hn
  exact (not_lt.mpr (b g)) (sum_lt_sum hn ⟨x,hx,h⟩)

theorem Best.arrow (b : Best F U f) (p : System U t F) (q : Profile F x M) (hx : x ∈ U)
    (a : Loss F x f) (hy : y ∈ M.src) (u : X) : ∃ z ∈ U, z ≠ u ∧ Arrow F f y z := by
  obtain ⟨i,j,h⟩ := q.forbid p.size hy f
  obtain ⟨k,r,e⟩ := p.protect f y u
  obtain ⟨σ,ha,hb⟩ := avoid_inverse p.size i j k r
  obtain ⟨z,hz,he⟩ := b.debit hx (a.trans_eq (h σ ha).symm)
  exact ⟨z,hz,by rintro rfl; exact (not_lt.mpr (e σ hb)) he,σ,he⟩

end FracDenom.Merger
