/-
A single finite witness for any nonempty family of positive fold constraints.
-/
import FracDenom.BlocksExtract

open Finset SimpleGraph
namespace FracDenom.Blocks


variable {K : Type} [Fintype K] {c d t n : ℕ} {s b : K → ℕ}
variable {V : Type} {G : SimpleGraph V}

abbrev Slots (s : K → ℕ) := Σ i, Fin (s i)

def key (s : K → ℕ) (u : Slots s) := u.1

theorem key_count [DecidableEq K] (s : K → ℕ) (i : K) : count (key s) i = s i := by
  rw [count,card_filter,Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [key]
  · intro j _ he
    simp [key,he]
  simp

omit [Fintype K] in
theorem key_onto (hs : ∀ i, 0 < s i) : Function.Surjective (key s) :=
  fun i => ⟨⟨i,⟨0,hs i⟩⟩,rfl⟩

def Fits (s b : K → ℕ) (t d : ℕ) :=
  ∃ v : K → ℕ, (∑ i, s i * v i) = t ∧ ∑ i, b i * v i ≤ d

theorem witness [Nonempty K] (c : ℕ) (hs : ∀ i, 0 < s i) (b : K → ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
       (∀ i, HasFold G (s i) (c*s i+b i)) ∧
       ∀ t d, d+2 < c → HasFold G t (c*t+d) → Fits s b t d := by
  classical
  let k := Classical.arbitrary K
  have : Nonempty (Slots s) := ⟨⟨k,⟨0,hs k⟩⟩⟩
  let G := test (Fin c) (key s) (key b)
  refine ⟨_,Fintype.ofFinite _,G,?_,?_⟩
  · intro i
    have he := offered (I := Fin c) (key s) (key b) i
    rw [owner_count,Fintype.card_fin,key_count,key_count] at he
    exact he
  intro t d h2 h
  have h' : HasFold G t (Fintype.card (Fin c)*t+d) := by rwa [Fintype.card_fin]
  have hv := extract (key_onto hs) (by rwa [Fintype.card_fin]) h'
  simpa only [key_count,Fits] using hv

end FracDenom.Blocks
