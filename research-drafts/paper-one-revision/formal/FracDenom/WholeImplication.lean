/-
All finite graph implications at the cost of one descent.
-/
import FracDenom.WholeTest
import FracDenom.LevelsTight

open Finset SimpleGraph
namespace FracDenom.Whole


open scoped Classical
open Blocks
variable {U I E K Ω : Type} [Fintype U] [Fintype I] [Fintype E] [Fintype K] [Fintype Ω]
variable {g : U → K} {e : E → K} {s d : K → ℕ} {c t : ℕ}

theorem witness [Nonempty K] (hc : 3 ≤ c) (hs : ∀ i, 0 < s i) (d : K → ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
       (∀ i, HasFold G (s i) (c*s i+d i)) ∧
       ∀ t, HasFold G t (c*t+(c-2)) → Fits s d t (c-2) ∨ Fits s d (t+1) 0 := by
  let k := Classical.arbitrary K
  have : Nonempty (Slots s) := ⟨⟨k,⟨0,hs k⟩⟩⟩
  let G := Blocks.test (Fin c) (key s) (key d)
  refine ⟨_,Fintype.ofFinite _,G,?_,?_⟩
  · intro i
    have he := offered (I:=Fin c) (key s) (key d) i
    rw [owner_count,Fintype.card_fin,key_count,key_count] at he
    exact he
  intro t h
  have h' : HasFold G t (Fintype.card (Fin c)*t+(Fintype.card (Fin c)-2)) := by
    rwa [Fintype.card_fin]
  have hv := Whole.extract (key_onto hs) (by rwa [Fintype.card_fin]) h'
  simpa only [Fits,Fintype.card_fin,key_count] using hv

theorem implication [Nonempty K] (hc : 3 ≤ c) (hs : ∀ i, 0 < s i) :
    (∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ i, HasFold G (s i) (c*s i+d i)) → HasFold G t (c*t+(c-2))) ↔
    Fits s d t (c-2) ∨ Fits s d (t+1) 0 := by
  constructor
  · intro e
    obtain ⟨V,j,G,h,w⟩ := Whole.witness hc hs d
    exact w t (e V j G h)
  rintro (h|h) V j G ho
  · exact h.gives ho
  exact Levels.descent hc (by simpa only [add_zero] using h.gives ho)

open IntegerLine Pentagon Palettes
variable {H : Finset (ℕ × ℕ)} [Nonempty H]

theorem rule (h : Bounds c H) :
    Entails H t (c*t+(c-2)) ↔ paid c H t (c-2) ∨ t+1 ∈ sums c H := by
  have e : t+1 ∈ sums c H ↔ paid c H (t+1) 0 := by
    have hc := h.high
    rw [← exact_iff h,← Blocks.product h (by omega),add_zero]
  rw [e]
  unfold paid
  rw [← Whole.implication h.high (fun i => h.pos _ i.property)]
  have he (i : H) : c*i.val.1+(i.val.2-c*i.val.1) = i.val.2 :=
    Nat.add_sub_of_le (h.floor _ i.property)
  simp only [he]
  exact ⟨fun e V j G hg => e V j G fun x hx => hg ⟨x,hx⟩,
    fun e V j G hg => e V j G fun i => hg i.val i.property⟩

theorem product (h : Bounds c H) :
    HasFold (graph (layer h)) t (c*t+(c-2)) ↔ paid c H t (c-2) ∨ t+1 ∈ sums c H :=
  (IntegerLine.test h).trans (Whole.rule h)

end FracDenom.Whole
