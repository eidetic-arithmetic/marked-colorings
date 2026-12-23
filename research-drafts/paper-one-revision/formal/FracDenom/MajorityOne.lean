/-
One residual layer is impossible.
-/
import FracDenom.MajorityVolume
import FracDenom.MajorityLimit
import FracDenom.MajorityThin

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

theorem Cover.short (p : Cover 1 P Q R M F) (hx : (emptyAt R).card ≤ (emptyAt P).card)
    (hy : (emptyAt R).card ≤ (emptyAt Q).card) : False := by
  let X := emptyAt P
  let Y := emptyAt Q
  let Z := emptyAt R
  have hz := p.thick
  have i : 2 ≤ X.card := hz.trans hx
  have j : 2 ≤ Y.card := hz.trans hy
  have k : 2 ≤ Z.card := hz
  have hall : Majority.box X Y Z ⊆ M.biUnion (fun a => cells X Y Z (F a)) := by
    rintro ⟨x,y,z⟩ ht
    obtain ⟨h,hh,e⟩ := (show x ∈ X ∧ y ∈ Y ∧ z ∈ Z by simpa [Majority.box] using ht)
    obtain ⟨a,ha⟩ := card_pos.mp (p.need h hh e)
    obtain ⟨hm,hh'⟩ := hit_mem.mp ha
    exact mem_biUnion.mpr ⟨a,hm,mem_cells.mpr ⟨⟨h,hh,e⟩,hh'⟩⟩
  have h : X.card*(Y.card*Z.card)+M.card*2 ≤ M.card*(X.card+Y.card+Z.card) := by
    have hk := (card_le_card hall).trans card_biUnion_le
    rw [Majority.box,card_product,card_product] at hk
    have he := box_incidence p.free
      (show X.Nonempty from card_pos.mp (by omega)) (show Y.Nonempty from card_pos.mp (by omega))
      (show Z.Nonempty from card_pos.mp (by omega)) (by omega)
    rw [incidence] at he
    exact (Nat.add_le_add_right hk _).trans he
  obtain ⟨hl,hm,hb⟩ := limit p.size hz hy hx (card_le_univ _) (card_le_univ _) p.gap h
  exact no_volume p.free i j k hm hl hb hall

theorem Cover.not_one (p : Cover h P Q R M F) : h ≠ 1 := by
  intro he
  subst h
  by_cases hx : (emptyAt Q).card ≤ (emptyAt P).card
  · rcases le_total (emptyAt R).card (emptyAt Q).card with hl|hl
    · exact p.short (hl.trans hx) hl
    exact p.rot.rot.short hl hx
  have ha := le_of_not_ge hx
  rcases le_total (emptyAt R).card (emptyAt P).card with hl|hl
  · exact p.short hl (hl.trans ha)
  exact p.rot.short ha hl

end FracDenom.Majority
