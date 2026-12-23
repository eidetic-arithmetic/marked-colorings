/-
The difference of the two sign counts is the signed transform
of the address histogram, for any event on the same symbols.
-/
import FracDenom.RadixLookup

open Finset
namespace FracDenom.Radix
open Branch
noncomputable section
open Classical

variable {A B W : Type} {n s : ℕ}

theorem tally_or (σ : Fin s → W → Bool) (p q : Test W) (h : ∀ x, p (σ x) → ¬ q (σ x)) :
    tally σ (fun a => p a ∨ q a) = tally σ p + tally σ q := by
  rw [tally_sum,tally_sum,tally_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : p (σ x)
  · simp [hp,h x hp]
  · simp [hp]

theorem sum_int (σ : Fin s → W → Bool) (p : Test W) :
    (tally σ p:ℤ) = ∑ x, if p (σ x) then 1 else 0 := by
  rw [tally_sum]
  push_cast
  rfl

namespace Grid

variable (G : Grid A n)

def cell (p : Test (Input A B)) (i : Place n) : Test (Input A B) := fun a => p a ∧ G.spot B i a
def plus (p : Test (Input A B)) (i : Place n) : Test (Input A B) := fun a => p a ∧ G.pos B i a
def minus (p : Test (Input A B)) (i : Place n) : Test (Input A B) := fun a => p a ∧ ¬ G.pos B i a

def counts (σ : Fin s → Input A B → Bool) (p : Test (Input A B)) (i : Place n) :=
  tally σ (G.cell p i)

theorem local_cell {d : ℕ} {p : Test (Input A B)} (hp : Local d p) (i : Place n) :
    Local (d+2) (G.cell p i) := hp.and (G.local_spot B i)

theorem local_plus {d : ℕ} {p : Test (Input A B)} (hp : Local d p) (i : Place n) :
    Local (d+2) (G.plus p i) := hp.and (G.local_pos B i)

theorem local_minus {d : ℕ} {p : Test (Input A B)} (hp : Local d p) (i : Place n) :
    Local (d+2) (G.minus p i) := hp.and (G.local_pos B i).not

variable {G} {σ : Fin s → Input A B → Bool}

theorem split_sum (h : G.Legal B s σ) (p : Test (Input A B)) :
    ∑ i, G.counts σ p i = tally σ p := by
  unfold counts
  simp_rw [tally_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨j,hj⟩ := h x
  rw [sum_eq_single j]
  · simp [cell,hj.spot]
  · intro i _ hi
    exact ite_eq_right fun e => hi ((hj.spot i).mp e.2).symm
  · simp

theorem difference (h : G.Legal B s σ) (p : Test (Input A B)) (i : Place n) :
    (tally σ (G.plus p i) : ℤ) - tally σ (G.minus p i) =
      G.transform (fun j => ↑(G.counts σ p j)) i := by
  unfold transform counts
  simp_rw [sum_int,Finset.mul_sum]
  rw [← sum_sub_distrib,sum_comm (f := fun j x =>
    G.entry i j * (if G.cell p j (σ x) then (1 : ℤ) else 0))]
  refine sum_congr rfl fun x _ => ?_
  obtain ⟨j,hj⟩ := h x
  rw [sum_eq_single j]
  · by_cases hp : p (σ x)
    · rcases G.signs i j with h|h <;> norm_num [plus,minus,cell,hj.spot,hj.pos,hp,h]
    · simp [plus,minus,cell,hp]
  · intro k _ hk
    simp [cell,hj.spot,Ne.symm hk]
  · simp

end Grid
end
end FracDenom.Radix
