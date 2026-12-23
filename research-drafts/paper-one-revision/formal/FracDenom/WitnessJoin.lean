/-
No two rows can meet exactly one label of a partition into three groups.
-/
import FracDenom.WitnessTransport
import FracDenom.WitnessCuts

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


def Triple (a b d : Option I) : Prop :=
  3 ≤ Fintype.card I ∧ ∀ i j : I, i ≠ j →
    (¬Hit a i j → (Hit b i j ↔ Hit d i j)) ∧
    (¬Hit b i j → (Hit d i j ↔ Hit a i j)) ∧
    (¬Hit d i j → (Hit a i j ↔ Hit b i j))

omit [Fintype I] in
theorem flip_union (f : Frame X I) (d : Disjoint S T) (i j : I) :
    flip (flip f S i j) T i j = flip f (S ∪ T) i j := by
  funext x
  ext a
  by_cases h : x ∈ S
  · have e : x ∉ T := Finset.disjoint_left.mp d h
    simp [flip,turn_apply,h,e]
  simp [flip,turn_apply,h]

theorem Low.link (p : Low L W m f) (d : Disjoint S T) (h : i ≠ j)
    (e : ¬Hit (tag W f S) i j) :
    Hit (tag W f T) i j ↔ Hit (tag W f (S ∪ T)) i j := by
  have q := p.fixed h e
  have hw := q.flipped T h
  rw [flip_union f d,p.flipped _ h,p.away q d] at hw
  split at hw <;> split at hw
  · exact iff_of_true (by assumption) (by assumption)
  · omega
  · omega
  exact iff_of_false (by assumption) (by assumption)

theorem Low.join (p : Low L W m f) (d : Disjoint S T) :
    Triple (tag W f S) (tag W f T) (tag W f (S ∪ T)) := by
  refine ⟨p.size,fun i j h => ?_⟩
  have h₁ := p.link d h
  have h₂ := p.link d.symm h
  rw [union_comm T S] at h₂
  exact ⟨h₁,fun e => (h₂ e).symm,fun e =>
    ⟨fun a => Classical.byContradiction fun b => e ((h₂ b).mp a),fun b => Classical.byContradiction fun a => e ((h₁ a).mp b)⟩⟩

variable {d : Option I}

theorem Triple.rotate (p : Triple a b d) : Triple b d a :=
  ⟨p.1,fun i j h => ⟨(p.2 i j h).2.1,(p.2 i j h).2.2,(p.2 i j h).1⟩⟩

theorem Triple.vacant (p : Triple a b d) (h : a = none) : b=d := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.1)
  apply recover p.1 (Classical.arbitrary I)
  exact fun i he => (p.2 _ _ he).1 (by simp [Hit,h])

end FracDenom.Witness
