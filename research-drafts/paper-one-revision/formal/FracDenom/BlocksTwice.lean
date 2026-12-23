/-
Every extra letter pays its block's weight in names seen at two distinct background rows.
-/
import FracDenom.BlocksExtra

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable {L : Finset (Names U I E) → Finset Ω} {r : Equiv.Perm U}

def twice (L : Finset (Names U I E) → Finset Ω) (u : U) (a : E) : Finset Ω :=
  univ.filter fun b => ∃ i j, i ≠ j ∧ b ∈ feed L u a i ∧ b ∈ feed L u a j

variable {u v : U} {a b : E} {o : Ω}

theorem twice_choice (h : o ∈ twice L u a) (k : I) :
    ∃ i, i ≠ k ∧ o ∈ feed L u a i := by
  obtain ⟨i,j,hne,hi,hj⟩ := (mem_filter.mp h).2
  by_cases he : i = k
  · subst k
    exact ⟨j,hne.symm,hj⟩
  exact ⟨i,he,hi⟩

theorem Law.twice (p : Law t d g e L) (ha : e a = g u) :
    p.value u ≤ (Blocks.twice L u a).card := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (by have := p.room.wide; omega : 0 < Fintype.card I)
  obtain ⟨q⟩ := arrange p.room (p.inserted ha k)
  have he : p.value u = q.b := by
    apply Square.agree _ _ (D := ∅) (J := {k}) (by simp) (by simp)
    intro i _ j hj
    simp only [mem_singleton] at hj
    simp [filled,hj]
  rw [he]
  apply q.turn.often k ∅ (by simp)
  intro i _ j _ h o hi hj
  simp [filled] at hi hj
  exact mem_filter.mpr ⟨mem_univ _,i,j,h,hi,hj⟩

theorem Law.distinct (p : Law t d g e L) (ha : e a = g u) (hb : e b = g v)
    (h : a ≠ b) : Disjoint (Blocks.twice L u a) (Blocks.twice L v b) := by
  apply Finset.disjoint_left.mpr
  intro o hp hq
  obtain ⟨j,_,_,hj,_⟩ := (mem_filter.mp hq).2
  obtain ⟨i,hk,hi⟩ := twice_choice hp j
  exact Finset.disjoint_left.mp (p.apart (extra_valid ha i) (extra_valid hb j)
    (extras h hk u v)) hi hj

theorem Law.off (p : Law t d g e L) (ha : e a = g u) (ho : o ∈ Blocks.twice L u a)
    (j : I) : o ∉ L (univ.image (base (fun _ => j))) := by
  obtain ⟨i,hi,he⟩ := twice_choice ho j
  exact Finset.disjoint_left.mp (p.apart (extra_valid ha i) (valid _ _ _)
    (extra_constant hi u a)) he

end FracDenom.Blocks
