/-
Use the two directions of a total order. A single pair of disjoint
sets satisfies even the complete collection of optional edges while
all tips receive arbitrary prescribed symbol sets.
-/
import FracDenom.DistantFork

open SimpleGraph Finset
namespace FracDenom.Distant
open Rings

variable {V U W Ω : Type} [Fintype U] [DecidableEq U] {p k g d L s n : ℕ}

theorem two_sets [Fintype Ω] [DecidableEq Ω] (hn : 2*s ≤ Fintype.card Ω) :
    ∃ X Y : Finset Ω, X.card = s ∧ Y.card = s ∧ Disjoint X Y := by
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq
    (show s ≤ (univ : Finset Ω).card by rw [card_univ]; omega)
  obtain ⟨Y,hy,he⟩ := exists_subset_card_eq
    (show s ≤ (univ \ X).card by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,hx]; omega)
  exact ⟨X,Y,hx,he,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (hy hj)).2 hi)⟩

def FreeTips (B : Mount V W U p k g d) (L : ℕ) : Prop :=
  ∀ (F : SimpleGraph V) {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, 0 < s → s ≤ k*L →
    extra p k s ≤ Fintype.card Ω →
    ∀ X : V → Finset Ω, (∀ i, (X i).card = s) →
    ∃ f : Fold (B.net F) Ω s, ∀ i, f.colors (B.tip i) = X i

variable [Fintype V]

noncomputable def up (x y : V) := decide (Fintype.equivFin V x < Fintype.equivFin V y)

theorem opposite {x y : V} (h : x ≠ y) : up x y ≠ up y x := by
  rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne h) with hl|hl <;>
    simp [up,hl,hl.not_gt]

noncomputable def direct (A : Cell (Bool × V) U p k g d) : Mount V (Bool × V) U p k g d :=
  ⟨A,fun x => ⟨fun y => (up x y,y),fun _ _ e => congrArg Prod.snd e⟩⟩

theorem clear {A : Cell (Bool × V) U p k g d} (h : Ratio p k) (ha : FreeFork A L) :
    FreeTips (direct A) L := by
  intro F Ω i j s hs hl hn X hx
  have hn' := (double_le h s).trans (((cost_bounds p k 1 s).1.trans
    (cost_bounds p k 1 s).2).trans hn)
  obtain ⟨U',W',hu,hw,he⟩ := two_sets hn'
  let Y (b : Bool) := if b then U' else W'
  have hy (b) : (Y b).card = s := by cases b <;> simp [Y,hu,hw]
  have hd {a b} (hm : a ≠ b) : Disjoint (Y a) (Y b) := by
    cases a <;> cases b
    · exact (hm rfl).elim
    · exact he.symm
    · exact he
    · exact (hm rfl).elim
  choose q hq hq' using fun x => ha hs hl hn _ Y (hx x) hy
  refine ⟨⟨fun x => (q x.1).colors x.2,fun x => (q _).size _,?_⟩,hq⟩
  rintro ⟨x,a⟩ ⟨y,b⟩ (e|e)
  · obtain ⟨e,f⟩ := e
    change x = y at e
    subst y
    exact (q x).separate f
  · obtain ⟨e,f,l⟩ := e
    change a = A.port (some (up x y,y)) at f
    change b = A.port (some (up y x,x)) at l
    simp only [f,l,hq']
    exact hd (opposite e.ne)

end FracDenom.Distant
