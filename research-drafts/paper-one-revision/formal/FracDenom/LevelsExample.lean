/-
Two and three hypotheses at rate five. The price at fold ten drops from 53 to 51.
-/
import FracDenom.LevelsTests

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

def Two (n : ℕ) :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasFold G 4 20 → HasFold G 7 35 → HasFold G 10 n

def Three (n : ℕ) :=
  ∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasFold G 4 20 → HasFold G 7 35 → HasFold G 6 31 → HasFold G 10 n

theorem two : Two 53 ∧ ¬ Two 52 := by
  refine ⟨fun _ _ _ h k => descent (c := 5) (t := 10) (by decide) (h.add k),?_⟩
  intro h
  have hs : ∀ i : Fin 2, 0 < ![4,7] i := by decide
  obtain ⟨v,he,-⟩ := (Blocks.implication (t := 10) (d := 2) (c := 5) (b := fun _ => 0)
    hs (by decide)).mp (fun V j G u => h V j G (u 0) (u 1))
  simp [Fin.sum_univ_succ] at he
  omega

theorem three : Three 51 ∧ ¬ Three 50 := by
  refine ⟨fun _ _ _ h _ k => h.add k,?_⟩
  intro h
  have hs : ∀ i : Fin 3, 0 < ![4,7,6] i := by decide
  obtain ⟨v,he,hv⟩ := (Blocks.implication (t := 10) (d := 0) (c := 5) (b := ![0,0,1])
    hs (by decide)).mp (fun V j G u => h V j G (u 0) (u 1) (u 2))
  simp [Fin.sum_univ_succ] at he hv
  omega

end FracDenom.Levels
