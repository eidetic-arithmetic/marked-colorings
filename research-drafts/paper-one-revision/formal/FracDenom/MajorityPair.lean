/-
The lower bound through each pair, for every possible pair of fixed coordinates.
-/
import FracDenom.MajorityLights
import FracDenom.MajorityTracks

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable {σ : Equiv.Perm I} {i j k l : I}

noncomputable def tally (P Q : I → ℕ) (M : Finset Ω) (F : Ω → I → I → I → Prop)
    (σ : Equiv.Perm I) (i : I) :=
  P i + Q (σ i) + (stock M F i (σ i)).card

theorem Cover.tracks (p : Cover h P Q R M F) (σ : Equiv.Perm I) :
    Tracks h (tally P Q M F σ) R (fun k => (extra M F σ k).card) := by
  have he (i k) : h ≤ tally P Q M F σ i + R k + (light M F σ i k).card := by
    have hb := (card_le_card (cover_light p.free σ i k)).trans (card_union_le _ _)
    unfold tally
    have := p.cell i (σ i) k
    omega
  refine ⟨?_,?_,?_⟩
  · have ht := p.total
    have hm := total_extra p.free σ
    simp only [mass,tally,sum_add_distrib,Pi.add_apply,Equiv.sum_comp] at ht ⊢
    omega
  · intro i k
    exact (he i k).trans (Nat.add_le_add_left (card_filter_le _ _) _)
  intro k
  have hb := sum_le_sum (s := univ) fun i _ => he i k
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,
    card_univ,smul_eq_mul] at hb
  exact hb.trans (Nat.add_le_add_left (double_light p.free σ k) _)

theorem Cover.pair (p : Cover h P Q R M F) (x y : I) :
    h-1 ≤ P x + Q y + (stock M F x y).card := by
  obtain ⟨z,hz⟩ := p.zr
  let σ := Equiv.swap x y
  have hU : mass (fun k => (extra M F σ k).card) ≤ Fintype.card I + 1 :=
    (le_trans (Nat.le_add_left ..) (total_extra p.free σ)).trans p.free_bound
  have he := (p.tracks σ).rich p.size p.rot.rot.plane_bound hU hz x
  simpa [tally,σ] using he

noncomputable def Cover.allow (p : Cover h P Q R M F) : Allowance P Q M.card (h-1) :=
  ⟨fun i j => (stock M F i j).card, stock_bound p.free _ _, p.pair⟩

end FracDenom.Majority
