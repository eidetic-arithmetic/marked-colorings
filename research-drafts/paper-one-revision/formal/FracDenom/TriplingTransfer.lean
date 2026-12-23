/-
The same graph and the same tests for every positive input fold and all three output folds.
-/
import FracDenom.TriplingBudget

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}
variable {w : Test C} {i j : Row C}
variable {A : V → Test C → Bool → Finset Ω}
variable {B : Fold (graph C G r) Ω t}

structure Setup (C : Finset (Fin n)) (G : SimpleGraph V) (r : V) : Prop where
  nine : C.card = 9
  conn : G.Connected
  tree : Rings.Toward G (Rings.parent G) r

theorem setup (g : 9 ≤ n) (u : G.Connected) :
    ∃ (C : Finset (Fin n)) (r : V), Setup C G r := by
  obtain ⟨C,_,i⟩ := exists_subset_card_eq (by rw [card_univ,Fintype.card_fin]; exact g :
    9 ≤ (univ : Finset (Fin n)).card)
  obtain ⟨r,w⟩ := (Rings.tree G).choose_spec u
  exact ⟨C,r,i,u,w⟩

theorem Setup.up (p : Setup C G r) (a : Slot k t) (h : HasFold G k (3*k+d)) :
    HasFold (graph C G r) t (cost n k t+d) := by
  have b := lift (wide p.nine) h r C
  rw [← full (wide p.nine)] at b
  unfold cost at *
  rw [add_right_comm _ _ d] at b ⊢
  exact slide a.2.1 b

theorem Setup.transfer (p : Setup C G r) (a : Slot k t) :
    HasFold (graph C G r) t (cost n k t) ↔ HasFold G k (3*k) := by
  refine ⟨fun h => ?_,fun h => p.up a (d:=0) h⟩
  exact bottom p.nine a.bottom.2 (first (wide p.nine) a.pos) p.conn p.tree (slide a.bottom.1 h)

theorem Setup.prices [Fintype V] (p : Setup C G r) (a : Slot k t)
    (h : HasFold G k (3*k+1)) :
    foldPrice (graph C G r) t = cost n k t + (if HasFold G k (3*k) then 0 else 1) := by
  exact (Doubling.one_of_two (fun _ => low p.nine a) (p.transfer a) (p.up a h)).eq

theorem triple (g : 9 ≤ n) (u : G.Connected) [Fintype V] (h : DegLE G d) :
    ∃ (X : Type) (_ : Fintype X) (H : SimpleGraph X),
      H.Connected ∧ DegLE H (factor n*(d+1)-1) ∧ Fintype.card X = factor n * Fintype.card V ∧
      ∀ k t, Slot k t → cost n k t ≤ foldPrice H t ∧
        (HasFold H t (cost n k t) ↔ HasFold G k (3*k)) ∧
        ∀ d, HasFold G k (3*k+d) → HasFold H t (cost n k t+d) := by
  obtain ⟨C,r,p⟩ := setup g u
  refine ⟨_,inferInstance,graph C G r,connected g u _ _,degree p.nine h r,order p.nine V,
    fun k t a => ⟨low p.nine a (foldPrice.has _ _),p.transfer a,fun _ => p.up a⟩⟩

end FracDenom.Tripling
