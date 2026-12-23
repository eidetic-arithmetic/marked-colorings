/-
The two kinds of cliques in the exchange graph of uniform sets.
-/
import FracDenom.MedianJoin
import FracDenom.ProductPath

open Finset SimpleGraph
namespace FracDenom.Median

variable {Ω α : Type} [DecidableEq Ω] [DecidableEq α] {s t : ℕ} {d : α} {H K T : Finset α}

abbrev Cell (α : Type) (s : ℕ) := {X : Finset α // X.card = s}

variable {X Y Z : Cell α s} {U : Cell α s → Finset Ω} {P Q : Cell α s → List Ω}

structure Flat (U : Cell α s → Finset Ω) : Prop where
  up : ∀ T : Finset α, T.card = s+1 → ∃ A, ∀ X : Cell α s, X.val ⊆ T → Fits (U X) A
  down : ∀ T : Finset α, T.card+1 = s → ∃ A, ∀ X : Cell α s, T ⊆ X.val → Fits (U X) A

structure Closed (U : Cell α s → Finset Ω) (H : Finset α) (P : Cell α s → List Ω) : Prop where
  clean : ∀ X, Clean (P X)
  glue : ∀ {X Y : Cell α s}, H ⊆ X.val → H ⊆ Y.val → ∀ {T : Finset α}, T.card = s+1 →
    X.val ⊆ T → Y.val ⊆ T → Match (U X) (U Y) (P X) (P Y)

omit [DecidableEq α] in
theorem closed_end (U : Cell α s → Finset Ω) (he : H.card = s) :
    Closed U H (fun _ => []) := by
  refine ⟨fun _ => by simp [Clean],?_⟩
  intro X Y hx hy T ht _ _
  have hv : X = Y := Subtype.ext ((eq_of_subset_of_card_le hx (X.property.trans he.symm).le).symm.trans
    (eq_of_subset_of_card_le hy (Y.property.trans he.symm).le))
  subst Y
  exact Match.refl ..

theorem contained (h : X.val ⊆ T) (g : Y.val ⊆ T) (ht : T.card = s+1)
    (hd : d ∈ X.val) (hn : d ∉ Y.val) : X.val ⊆ insert d Y.val := by
  have hh := eq_of_subset_of_card_le (insert_subset (h hd) g)
    (by rw [ht,card_insert_of_notMem hn,Y.property])
  rw [hh]
  exact h

theorem common_lower (hx : H ⊆ X.val) (hy : H ⊆ Y.val) (h : X.val ⊆ T)
    (g : Y.val ⊆ T) (ht : T.card = s+1) (hh : H.card < s) :
    ∃ K, H ⊆ K ∧ K ⊆ X.val ∧ K ⊆ Y.val ∧ K.card+1 = s := by
  have hl := card_le_card (union_subset h g)
  have he := card_union_add_card_inter X.val Y.val
  rw [X.property,Y.property] at he
  obtain ⟨K,hk,hk',he'⟩ := exists_subsuperset_card_eq (subset_inter hx hy)
    (show H.card ≤ s-1 by omega) (by omega)
  exact ⟨K,hk,hk'.trans inter_subset_left,hk'.trans inter_subset_right,by omega⟩

theorem exchanges {β : Type} (f : Cell α s → β)
    (h : ∀ X Y : Cell α s, (X.val ∪ Y.val).card ≤ s+1 → f X = f Y) (X Y : Cell α s) :
    f X = f Y := by
  by_cases e : X.val = Y.val
  · rw [show X = Y from Subtype.ext e]
  obtain ⟨a,b,C,hc,hk,hl,-,-⟩ := Palettes.closer (X.property.trans Y.property.symm) e
  let Z : Cell α s := ⟨C,hk.trans X.property⟩
  exact (h X Z (hc.close.union Z.property)).trans (exchanges f h Z Y)
termination_by (X.val \ Y.val).card

end FracDenom.Median
