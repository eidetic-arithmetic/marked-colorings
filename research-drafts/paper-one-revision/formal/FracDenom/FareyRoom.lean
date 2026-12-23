/-
Fresh letters and sets avoiding a short list of specified letters.
-/
import FracDenom.FareyContext

open Finset
namespace FracDenom.Farey
open Palettes

variable {V W : Type} [DecidableEq V] {a b x y z w : V}
    {R S T : Finset V} {k : ℕ} {c : Finset V → W}

theorem member (h : 3 ≤ R.card) (x y : V) : ∃ u ∈ R, u ≠ x ∧ u ≠ y := by
  have hl : ({x,y} : Finset V).card ≤ 2 := by simp [card_le_two]
  obtain ⟨u,hu,he⟩ := exists_mem_notMem_of_card_lt_card (hl.trans_lt h)
  exact ⟨u,hu,by simpa using he⟩

variable [Fintype V]

theorem fresh (h : R.card+4 < Fintype.card V) (a b x y : V) :
    ∃ u, u ∉ R ∧ u ≠ a ∧ u ≠ b ∧ u ≠ x ∧ u ≠ y := by
  let E := insert a (insert b (insert x (insert y R)))
  have hl : E.card ≤ R.card+4 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_insert_le ..))))))
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    ((hl.trans_lt h).trans_eq (card_univ (α := V)).symm)
  simp [E] at hu
  exact ⟨u,hu.2.2.2.2,hu.1,hu.2.1,hu.2.2.1,hu.2.2.2.1⟩

theorem Width.fresh (m : Width k V) (h : R.card ≤ k+2) (a b x y : V) :
    ∃ u, u ∉ R ∧ u ≠ a ∧ u ≠ b ∧ u ≠ x ∧ u ≠ y :=
  Farey.fresh (by have := m.depth; have := m.spare; omega) a b x y

theorem Width.choose (m : Width k V) (a b x y : V) (d : ℕ) (hd : d ≤ k) :
    ∃ U : Finset V, U.card = d ∧ a ∉ U ∧ b ∉ U ∧ x ∉ U ∧ y ∉ U := by
  let E : Finset V := {a,b,x,y}
  have he : E.card ≤ 4 :=
    (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le)))))
  have hu : d ≤ Eᶜ.card := by rw [card_compl]; have := m.spare; omega
  obtain ⟨U,hU,hs⟩ := exists_subset_card_eq hu
  have hv (u) (e : u ∈ E) : u ∉ U := fun h => mem_compl.mp (hU h) e
  exact ⟨U,hs,hv _ (by simp [E]),hv _ (by simp [E]),hv _ (by simp [E]),hv _ (by simp [E])⟩

end FracDenom.Farey
