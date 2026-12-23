/-
Pairs through one fixed row distinguish all labels, including the inactive label.
-/
import FracDenom.WitnessMix

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}


theorem center (hc : 3 ≤ Fintype.card I) (a : Option I) (r : I) :
    (∀ i : I, i ≠ r → Hit a i r) ↔ a = some r := by
  refine ⟨fun h => ?_, fun e _ _ => Or.inr e⟩
  by_contra he
  obtain ⟨u,hu,_⟩ := third hc r r
  obtain ⟨v,hv,hvu⟩ := third hc r u
  exact hvu (Option.some.inj (((h v hv).resolve_right he).symm.trans
    ((h u hu).resolve_right he)))

theorem recover (hc : 3 ≤ Fintype.card I) (r : I)
    (h : ∀ i : I, i ≠ r → (Hit a i r ↔ Hit b i r)) : a = b := by
  have e : a = some r ↔ b = some r := by
    rw [← center hc a r,← center hc b r]
    exact forall_congr' fun i => forall_congr' (h i)
  by_cases ha : a = some r
  · exact ha.trans (e.mp ha).symm
  have hb := mt e.mpr ha
  cases a with
  | some i =>
    have hi : i ≠ r := by simpa using ha
    exact (((h i hi).mp (.inl rfl)).resolve_right hb).symm
  | none =>
    cases b with
    | some i =>
      have hi : i ≠ r := by simpa using hb
      exact ((h i hi).mpr (.inl rfl)).resolve_right ha
    | none => rfl

theorem Low.inactive (p : Low L W m f) (h : ∀ i j : I, i ≠ j → L (mix f S i j) ≤ m) :
    tag W f S = none := by
  cases he : tag W f S with
  | none => rfl
  | some i =>
    obtain ⟨r,hr,_⟩ := third p.size i i
    exact (not_lt_of_ge (h r i hr) ((p.hit S hr).mp (.inr he))).elim

theorem Low.empty (p : Low L W m f) : tag W f ∅ = none := by
  apply p.inactive
  intro i j _
  rw [show mix f ∅ i j = row f j by ext; simp [mix,row]]
  exact (p.bounded f j).trans_eq p.eq

end FracDenom.Witness
