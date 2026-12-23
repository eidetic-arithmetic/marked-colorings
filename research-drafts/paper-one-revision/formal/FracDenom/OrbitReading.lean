/-
One circular coordinate or one Kneser coordinate. Either can place a unique short reading on any letter.
-/
import FracDenom.OrbitAligned

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {I : Type} {D : I → ℕ} {k l : I} {i j : Site p}
variable {R S : Series p D} {A : Extra p → Tuples p D → Prop} {C : Site p → Extra p}
variable {x : Option I → ℕ}


open Rings (arc arc_card)
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {b : ℕ}
variable {F : Fold (graph p D) Ω (fold p b)}

theorem occasional (w : Color p) : ∃ C : Site p → Color p, Maps C ∧ ∀ y,
    (univ.filter (fun i => y ∈ arc p.m (C i))).card = p.h-1 ↔ y = w := by
  let z := (label 0 w).val
  refine ⟨pivot p z,pivot_maps p z,fun y => ?_⟩
  have hm : (univ.filter (fun i => y ∈ arc p.m (pivot p z i))) =
      tile (z:Site p) (label z y).val := by
    ext i
    rw [mem_filter,and_iff_right (mem_univ _),active_letter]
  have hc : span p (label z y).val ≤ p.q := by
    have := p.left.room
    unfold span; split <;> omega
  rw [hm,tile,arc_card hc,span]
  have he : (label z y).val = 0 ↔ y = w := by
    rw [← ZMod.val_zero (n := p.n), (ZMod.val_injective p.n).eq_iff]
    have hl : label z w = 0 := by simp [z,label]
    rw [← hl,(label_injective z).eq_iff]
  have := p.rank
  split_ifs with eq
  · exact iff_of_true rfl (he.mp eq)
  exact iff_of_false (by omega) (mt he.mpr eq)

def Letter (p : Band) (D : I → ℕ) : Option I → Type
  | none => Color p
  | some k => Name p (D k)

def marked (y : Color p) (X : Tuples p D) : (k : Option I) → Letter p D k → Prop
  | none,w => w ∈ arc p.m y
  | some k,w => w ∈ (X k).val

theorem reading [Fintype I] (hn : Fintype.card Ω = size p b) (o : Ω) :
    ∃ k, ∃ w : Letter p D k,
      ∀ y X, o ∈ F.colors (y,X) ↔ marked y X k w := by
  rcases (meeting p.rank F hn o).star with ⟨x,hx⟩|⟨k,x,hx⟩
  · exact ⟨none,x,hx⟩
  exact ⟨some k,x,hx⟩

def defaultLetter (p : Band) (D : I → ℕ) : (k : Option I) → Letter p D k
  | none => (0:Color p)
  | some k => (0:Name p (D k))

end FracDenom.Orbit
