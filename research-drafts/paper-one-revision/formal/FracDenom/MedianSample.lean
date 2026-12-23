/-
An odd sample from the Kneser graph on two rows and one blank, and rounding of all lists at once.
-/
import FracDenom.MedianMissing

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω I : Type} [DecidableEq Ω] {s t : ℕ} {G : SimpleGraph I}

abbrev Wing (s : ℕ) := ZMod (2*s+1)
abbrev Spot (s : ℕ) := Cell (Wing s) s

open Rings

def sample (s : ℕ) (i : Wing s) : Spot s := ⟨arc s i,arc_card (by omega) _⟩

theorem samples (hs : 0 < s) (i : Wing s) :
    edges (sample s i) (sample s (Equiv.addRight (s : Wing s) i)) := by
  have h : Ratio (2*s+1) s := by
    refine ⟨hs,by omega,Nat.Coprime.symm ?_⟩
    rw [mul_comm 2 s,Nat.coprime_mul_left_add_right]
    exact Nat.coprime_one_right _
  exact disjoint_of_adj (jump h i le_rfl (by omega))

theorem round (hs : 0 < s) (U : I → Spot s → Finset Ω)
    (hu : ∀ i X, (U i X).card = t) (hf : ∀ i, Flat (U i))
    (hn : ∀ i, ∃ j, G.Adj i j)
    (he : ∀ i j, G.Adj i j → ∃ R g, Pairing edges (U i) (U j) R g) :
    Nonempty (Fold G Ω t) := by
  have h : Fintype.card (Wing s) = 2*s+1 := ZMod.card _
  have v := linked h
  choose P hp hb using fun i => best (sample s) ((hf i).track h)
  let a := sample s 0
  let A i := root (P i a) (U i a)
  have ha (i) : t ≤ (A i).card := by
    obtain ⟨j,hj⟩ := hn i
    obtain ⟨R,g,w⟩ := he i j hj
    exact (hp i).bound w v (hb i) (hu i) a
  choose T ht hc using fun i => exists_subset_card_eq (ha i)
  refine ⟨T,hc,?_⟩
  intro i j e
  obtain ⟨R,g,w⟩ := he i j e
  exact ((hp i).separate (hp j) w v (hb i) (hb j) h _ (samples hs) a).mono (ht i) (ht j)

end FracDenom.Median
