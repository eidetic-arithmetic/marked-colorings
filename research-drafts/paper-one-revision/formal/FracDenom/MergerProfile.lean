/-
Represent a weight by its loss event, recording no marks for a constant weight.
-/
import FracDenom.MergerParity

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


def Loss (F : (X → I) → Finset Ω) (x : X) (f : Frame X I) := one F x f < peak F x

def Fixed (F : (X → I) → Finset Ω) (x : X) := ∀ f, one F x f = peak F x

def Group (F : (X → I) → Finset Ω) (x : X) (M : Marks X I) :=
  ∀ f, Loss F x f ↔ SameRow M f

def ModTwo (F : (X → I) → Finset Ω) (x : X) (M : Marks X I) :=
  Fintype.card I = 3 ∧ ∀ f, Loss F x f ↔ Evenly M f

def Profile (F : (X → I) → Finset Ω) (x : X) (M : Marks X I) :=
  (M.src = ∅ ∧ Fixed F x) ∨ ((∃ f, Loss F x f) ∧ (Group F x M ∨ ModTwo F x M))

theorem not_loss : ¬Loss F x f ↔ one F x f = peak F x :=
  ⟨fun h => le_antisymm (below F x f) (le_of_not_gt h),fun h => not_lt_of_ge h.ge⟩

theorem System.profile (p : System U t F) (x : X) : ∃ M, Profile F x M := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  by_cases h : Fixed F x
  · exact ⟨⟨∅,fun _ => Classical.arbitrary I⟩,.inl ⟨rfl,h⟩⟩
  obtain ⟨m,A,⟨f,hf⟩,q⟩ := p.rule x
  obtain ⟨M,he,hg⟩ := marks_of_option A
  have hm : m < peak F x := by
    by_contra! hn
    apply h
    intro g
    have := q.band g
    have := below F x g
    omega
  refine ⟨M,.inr ⟨⟨f,hf.trans_lt hm⟩,?_⟩⟩
  have hu := p.gap x f
  rcases q with q|⟨hc,e,q⟩
  · left
    intro g
    rw [← together_iff he (hg g)]
    unfold Loss
    rw [q g]
    split
    · exact iff_of_true (by omega) (by assumption)
    exact iff_of_false (by omega) (by assumption)
  right
  have hb : Witness.Balanced A e f := by
    rw [q f] at hf
    split at hf
    · assumption
    omega
  refine ⟨hc,fun g => ?_⟩
  rw [← parity_iff hc hg hb]
  unfold Loss
  rw [q g]
  split
  · exact iff_of_true (by omega) (by assumption)
  exact iff_of_false (by omega) (by assumption)

end FracDenom.Merger
