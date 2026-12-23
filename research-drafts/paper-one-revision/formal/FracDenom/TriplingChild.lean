/-
Two complementary rows transmit a common set from the parent to a child.
-/
import FracDenom.TriplingRoot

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

def Common (B : Fold (graph C G r) Ω t) (w : Test C) (D : Finset Ω) (k : ℕ)
    (Q : Finset (Finset (Fin n))) (R : Finset Ω) (x : V) :=
  ∃ N ⊆ R, N.card = k ∧ ∀ e ∈ Q, view B w D x false e = N

variable [Fintype Ω]

theorem Ready.omit_parent (p : Ready B k U J D P w) (q : Linked Q) (s : Q ⊆ J)
    (a : ∀ e ∈ Q, view B w D y false e = N) (l : link G x y u false) (j : e ∈ Q) :
    view B w D x u e ⊆ w.val.biUnion P \ N ∧ k ≤ (view B w D x u e).card := by
  obtain ⟨f,i,d⟩ := q.next j
  have b := p.separate l (s j) (s i) d
  rw [a f i] at b
  exact ⟨fun _ h => mem_sdiff.mpr ⟨p.allowed _ _ (s j) h,disjoint_left.mp b h⟩,
    p.enough _ _ (s j)⟩

theorem Ready.child (p : Ready B k U J D P w) (q : Linked Q) (s : Q ⊆ J)
    (g : G.Adj x (Rings.parent G x))
    (a : Common B w D k Q (w.val.biUnion P) (Rings.parent G x)) :
    Common B w D k Q (w.val.biUnion P) x := by
  obtain ⟨N,b,t,m⟩ := a
  have c : (w.val.biUnion P \ N).card = 2*k := by
    rw [card_sdiff_of_subset b,p.three,t]; omega
  have left : link G x (Rings.parent G x) false false := g
  have right : link G x (Rings.parent G x) true false := Or.inr ⟨g,rfl⟩
  have u : link G x x false true := Or.inl rfl
  obtain ⟨L,h,e,v⟩ := linked_rows q c (view B w D x false) (view B w D x true)
    (fun _ j => p.omit_parent q s m left j) (fun _ j => p.omit_parent q s m right j)
    (fun _ i _ j d => p.separate u (s i) (s j) d)
  exact ⟨L,h.trans sdiff_subset,e,v⟩

theorem Ready.along (p : Ready B k U J D P w) (q : Linked Q) (s : Q ⊆ J)
    (a : Rings.Toward G (Rings.parent G) r) (x : V) :
    Common B w D k Q (w.val.biUnion P) x := by
  have root : Common B w D k Q (w.val.biUnion P) r :=
    ⟨P (key w),fun _ j => mem_biUnion.mpr ⟨_,key_in w,j⟩,p.groups.size _ (key_in _),
      fun _ j => p.root (s j)⟩
  suffices b : ∀ m, ∀ y, G.dist y r ≤ m → Common B w D k Q (w.val.biUnion P) y from
    b (G.dist x r) x le_rfl
  intro m
  induction m with
  | zero =>
    intro y l
    by_cases t : y = r
    · rwa [t]
    have := (a _ t).2
    omega
  | succ m ih =>
    intro y l
    by_cases t : y = r
    · rwa [t]
    obtain ⟨i,j⟩ := a _ t
    exact p.child q s i (ih _ (by omega))

end FracDenom.Tripling
