/-
Reading an input coloring and excluding a missing name at the lowest of the three folds.
-/
import FracDenom.TriplingChild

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

theorem extract [Fintype Ω] (p : Budget C Ω t k) (B : Fold (graph C G r) Ω t)
    (h : G.Connected) (a : Rings.Toward G (Rings.parent G) r) :
    HasFold G k (3*k) := by
  obtain ⟨U,J,D,P,w,b⟩ := p.ready B h
  obtain ⟨Q,s,q⟩ := b.route.circuit
  obtain ⟨e,j⟩ := q.start
  obtain ⟨f,l,d⟩ := q.next j
  have v (x) : ∃ N ⊆ w.val.biUnion P, N.card = k ∧ ∀ e ∈ Q, view B w D x false e = N :=
    b.along q s a x
  choose L i z m using v
  rw [← b.three]
  refine Doubling.from_pool _ L i z ?_
  intro x y g
  rw [← m x e j,← m y f l]
  exact b.separate g (s j) (s l) d

theorem bottom (c : C.card = 9) (f : t + 2 = 3*k) (s : m + 4 = n*k)
    (h : G.Connected) (a : Rings.Toward G (Rings.parent G) r)
    (u : HasFold (graph C G r) t m) : HasFold G k (3*k) := by
  obtain ⟨Ω,i,w,⟨B⟩⟩ := u
  exact extract ⟨c,f,by rw [w,s]⟩ B h a

theorem bottom_lower (c : C.card = 9) (f : t + 2 = 3*k) (s : m + 4 = n*k)
    (u : HasFold (graph C G r) t d) : m ≤ d := by
  by_contra! h
  obtain ⟨Ω,i,w,⟨B⟩⟩ := u.pad (show d ≤ m-1 by omega)
  let l : Ω ↪ Option Ω := ⟨some,Option.some_injective _⟩
  have p : Budget C (Option Ω) t k := ⟨c,f,by rw [Fintype.card_option,w]; omega⟩
  obtain ⟨T,j,g⟩ := (p.central (B.rename l) r).used none
  rw [at_center _ _ j] at g
  obtain ⟨o,_,v⟩ := mem_map.mp g
  cases (show some o = none from v)

end FracDenom.Tripling
