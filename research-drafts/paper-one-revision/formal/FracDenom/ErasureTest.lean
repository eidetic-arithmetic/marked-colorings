/-
Leaving out a single coordinate decides all the independent
finite interpolations at once. No budget is imposed on the
omitted fold when constructing the test graph.
-/
import FracDenom.ErasureOne
import FracDenom.ErasureFinite

open SimpleGraph Finset
namespace FracDenom.Erasure
open Swing Rings Interpolation

variable {t p a b : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}
    (h : Step f p) (e : Before p E) (hr : Ratio a b) (hl : ∀ s, a*s ≤ b*f s)

def Gap (f : ℕ → ℕ) (t : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    f t < foldPrice G t ∧ ∀ s, s ≠ t → foldPrice G s ≤ f s

theorem gap (hp : Price (bump f t)) : Gap f t := by
  obtain ⟨V,i,G,hg⟩ := hp
  exact ⟨_,i,G,by simp [hg,bump],fun s hs => by simp [hg,bump,hs]⟩

theorem singleton (ht : t < p) : Before p {t} :=
  fun _ he => (mem_singleton.mp he).trans_lt ht

theorem detect (ht : t < p) : Gap f t ↔
    ¬HasFold (product h (singleton ht) hl) t (f t) := by
  rw [← foldPrice.le,not_le]
  constructor
  · rintro ⟨V,i,G,hu,hb⟩
    exact hu.trans_le (largest h _ hl (G := G) (fun _ he => hb _ (mt mem_singleton.mpr he)) t)
  exact fun hu => ⟨_,inferInstance,_,hu,fun _ he => fits h _ hl _ (mt mem_singleton.mp he)⟩

include hr hl in
theorem room (s : ℕ) : 2*s ≤ f s := by
  have he := (Nat.mul_le_mul_right s hr.room.le).trans (hl s)
  rw [mul_comm 2 b,mul_assoc] at he
  exact Nat.le_of_mul_le_mul_left he hr.den

include hr in
theorem test (hf : Price f) (ht : t < p) : Price (bump f t) ↔
    ¬HasFold (product h (singleton ht) hl) t (f t) := by
  refine ⟨fun hp => (detect h hl ht).mp (gap hp),fun hu => ?_⟩
  exact squeeze hf (Palettes.connected hr _) (room hr hl t)
    (Nat.lt_of_not_ge (mt foldPrice.le.mp hu))
    (fun _ he => fits h _ hl _ (mt mem_singleton.mp he))

include hr hl in
theorem independent (hf : Price f) (t : ℕ) : Price (bump f t) ↔ Gap f t := by
  obtain ⟨p,ht,h⟩ := choose_step hf t
  rw [test h hr hl hf ht,detect h hl ht]

theorem triple (hu : ∀ s, 3*s ≤ f s) (s : ℕ) : 3*s ≤ 1*f s :=
  (hu s).trans_eq (one_mul _).symm

theorem decide_all (hu : ∀ s, 3*s ≤ f s) : Universal f E ↔
    (∀ s ≤ rangeBound p (Fintype.card (Palettes.Point
      (layer h (none p) (triple hu)))),
        foldPrice (product h (none p) (triple hu)) s
          = f s) ∧
    ∀ t, ∀ ht : t ∈ E, ¬HasFold (product h (singleton (e t ht)) (triple hu)) t (f t) := by
  rw [universal_iff hu,← finite_test (hu := fun s => by have := hu s; omega)]
  have hc : Ratio 3 1 := ⟨by decide,by decide,by decide⟩
  exact ⟨fun hs => ⟨hs.1,fun t ht => (test h hc _ hs.1 (e t ht)).mp (hs.2 t ht)⟩,
    fun hs => ⟨hs.1,fun t ht => (test h hc _ hs.1 (e t ht)).mpr (hs.2 t ht)⟩⟩

end FracDenom.Erasure
