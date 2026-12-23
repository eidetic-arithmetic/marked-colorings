/-
Several disjoint switches. At the tight budget all the first
lists agree. A closed switch cuts out the corresponding zero face.
-/
import FracDenom.TrayPins

open SimpleGraph Finset
namespace FracDenom.Tray

variable {J V Ω : Type} {s r t u d g Q : ℕ} {z w : J → ℕ} {A : Set J} {S : Table J}

def off (A : Set J) (z : J → ℕ) := ∀ j ∈ A, z j = 0

structure Rack (J V : Type) where
  graph : Set J → SimpleGraph V
  x : J → V
  y : J → V

namespace Rack
variable (P : Rack J V)

def values [DecidableEq Ω] (f : Fold (P.graph A) Ω s) (j : J) := f.joint (P.x j) (P.y j)

def same (f : Fold (P.graph A) Ω s) := ∀ i j, f.colors (P.x i) = f.colors (P.x j)

def gives (A : Set J) (s r : ℕ) (z : J → ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold (P.graph A) Ω s),
    Fintype.card Ω = r ∧ P.same f ∧ P.values f = z

structure Works [Fintype V] [DecidableEq V] (S : Table J) (Q d g : ℕ) : Prop where
  connected : ∀ A, (P.graph A).Connected
  degree : ∀ A, DegLE (P.graph A) d
  wide : ∀ A, g ≤ (P.graph A).egirth
  lower : ∀ A, 3 ≤ fracChromaticNumber (P.graph A)
  toggle : ∀ A j, P.graph (insert j A) = P.graph A ⊔ edge (P.x j) (P.y j)
  marked : ∀ A j, (P.graph A).Adj (P.x j) (P.y j) ↔ j ∈ A
  separate : ∀ i j, P.x i ≠ P.y j
  first : Function.Injective P.x
  second : Function.Injective P.y
  tight : ∀ A j, NoSlack (P.graph A) 3 (P.x j) ∧ NoSlack (P.graph A) 3 (P.y j)
  sound : ∀ {A Ω} [Fintype Ω] [DecidableEq Ω] {s}, Fintype.card Ω = 3*s →
    ∀ f : Fold (P.graph A) Ω s, P.same f ∧ (s,P.values f) ∈ S ∧ off A (P.values f)
  complete : ∀ {A s z}, (s,z) ∈ S → off A z → P.gives A s (3*s) z
  spare : ∀ {A s z}, 0 < s → s ≤ Q → (∀ j, z j ≤ s) → off A z → P.gives A s (3*s+1) z

theorem empty (A : Set J) : P.gives A 0 0 0 :=
  ⟨Fin 0,inferInstance,inferInstance,⟨fun _ => ∅,fun _ => rfl,by simp⟩,rfl,fun _ _ => rfl,by ext; simp [values,Fold.joint]⟩

variable {P}

theorem gives.add (h : P.gives A s r z) (k : P.gives A t u w) : P.gives A (s+t) (r+u) (z+w) := by
  obtain ⟨Ω,i,j,f,rfl,hf,rfl⟩ := h
  obtain ⟨Ξ,l,m,e,rfl,he,rfl⟩ := k
  refine ⟨_,inferInstance,inferInstance,f.sum e,Fintype.card_sum,?_,?_⟩
  · intro a b
    simp only [Fold.sum,hf a b,he a b]
  · exact funext fun j => Fold.sum_joint ..

theorem combine {U : Set (Record J)} (p : Record J) (h : p ∈ AddSubmonoid.closure U)
    (make : ∀ y ∈ U, off A y.2 → P.gives A y.1 (3*y.1) y.2)
    (ho : off A p.2) : P.gives A p.1 (3*p.1) p.2 := by
  induction h using AddSubmonoid.closure_induction with
  | mem y hy => exact make y hy ho
  | zero => exact P.empty A
  | add y z _ _ hy hz =>
    have hl : off A y.2 := fun j hj => (Nat.add_eq_zero_iff.mp (ho j hj)).1
    have hr : off A z.2 := fun j hj => (Nat.add_eq_zero_iff.mp (ho j hj)).2
    rw [Prod.fst_add,Prod.snd_add,mul_add]
    exact (hy hl).add (hz hr)

theorem gives.pair (h : P.gives A s r z) (j : J) : pairCount (P.graph A) (P.x j) (P.y j) s r (z j) := by
  obtain ⟨Ω,i,l,f,hc,-,rfl⟩ := h
  exact ⟨Ω,i,l,f,hc,fun _ => rfl⟩

theorem gives.fold (h : P.gives A s r z) : HasFold (P.graph A) s r := by
  obtain ⟨Ω,i,l,f,hc,-,-⟩ := h
  exact ⟨Ω,i,hc,⟨f⟩⟩

end Rack
end FracDenom.Tray
