/-
The same triangle construction can also use a fixed second input.
This supplies the zero digit of a binary coefficient.
-/
import FracDenom.PetalMean

namespace FracDenom.Petal
open Balance Excess Halves

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m x y z n : ℕ}
    {X Y Z : State Ω k} {P : Rule}

def half := mean (side₁₃ (.low 1) idle)

theorem half_rule : Sketch half 39 := mean_rule (blank.first (by decide))

theorem half_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : half.holds false m X Y Z) : meet X Y + m ≤ 2*meet X Z := by
  obtain ⟨U,⟨hu,_⟩,e⟩ := mean_le hn hk p
  rw [meet_comm Y X] at e
  have h : m ≤ meet Y U := by simpa using (show 1*m ≤ meet Y U from hu)
  omega

theorem half_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hx : m ≤ meet X Y ∧ meet X Y ≤ 2*m)
    (he : meet X Y+m = 2*meet X Z) : half.holds true m X Y Z := by
  apply mean_fill hn hk (by omega) (by omega) he (meet_comm Y X) rfl
  intro U e
  exact ⟨show 1*m = meet Y U by rw [one_mul,e],trivial⟩

theorem skip_rule (h : Sketch P n) : Sketch (via P half) (n+40) := h.via half_rule

theorem skip_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : (via P half).holds false m X Y Z) :
    ∃ U, P.holds false m X Y U ∧ meet X U + m ≤ 2*meet X Z := by
  obtain ⟨U,h,q,_⟩ := p
  exact ⟨U,h,half_le hn hk q⟩

theorem skip_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hy : m ≤ y ∧ y ≤ 2*m) (e : y+m = 2*meet X Z)
    (fill : ∀ U, meet X U = y → P.holds true m X Y U) :
    (via P half).holds true m X Y Z := by
  obtain ⟨R,hr,er,he⟩ := take_in (S := Finset.univ) (A := X.val) (a := y) (b := k)
    (by omega) (by rw [Finset.inter_univ,X.property]; omega)
    (by rw [Finset.inter_univ,X.property,Finset.card_univ]; omega)
  let U : State Ω k := ⟨R,er⟩
  have hu : meet X U = y := he
  exact ⟨U,fill _ hu,half_fill hn hk (by rwa [hu]) (by rwa [hu]),trivial⟩

end FracDenom.Petal
