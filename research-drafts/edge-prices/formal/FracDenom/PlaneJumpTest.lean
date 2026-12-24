/-
Finite list tests on the ordered edge list of the nine-position graph.
-/
import FracDenom.PlaneJumpProjection

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {F : V → Option (Fin 2)} {f : V → Fin 9}


abbrev Pair := Fin 9 × Fin 9

def Present (G : SimpleGraph V) (f : V → Fin 9) (p : Pair) :=
  ∃ i j, f i = p.1 ∧ f j = p.2 ∧ G.Adj i j

def Test (E : List Pair) (s n : ℕ) (L : Fin 9 → Finset (Fin n)) :=
  (∀ i, #(L i) = s) ∧ ∀ e ∈ E, Disjoint (L e.1) (L e.2)

instance (E : List Pair) (s n : ℕ) (L : Fin 9 → Finset (Fin n)) :
    Decidable (Test E s n L) := by unfold Test; infer_instance

def admits (E : List Pair) (s n : ℕ) := ∃ L, Test E s n L

def outside (D : List (Fin 9)) :=
  positions.filter fun e => decide (e.1 ∉ D ∧ e.2 ∉ D)

def without (D : List Pair) := positions.filter fun e => decide (e ∉ D)

theorem use_test (p : Projection G a b f) {E : List Pair}
    (h : ∀ e ∈ positions, Present (G ⊔ edge a b) f e → e ∈ E) (l : admits E s n) :
    HasFold (G ⊔ edge a b) s n := by
  obtain ⟨L,t,k⟩ := l
  refine ⟨Fin n,inferInstance,Fintype.card_fin _,⟨⟨fun i => L (f i),fun i => t _,?_⟩⟩⟩
  intro i j u
  rcases p.sends u with q|q
  · exact k (f i,f j) (h _ q ⟨i,j,rfl,rfl,u⟩)
  exact (k (f j,f i) (h _ q ⟨j,i,rfl,rfl,u.symm⟩)).symm

theorem use_outside (p : Projection G a b f) {D : List (Fin 9)}
    (l : admits (outside D) s n) (h : ∀ i, f i ∉ D) : HasFold (G ⊔ edge a b) s n := by
  apply use_test p _ l
  rintro ⟨x,y⟩ e ⟨i,j,rfl,rfl,_⟩
  exact List.mem_filter.mpr ⟨e,decide_eq_true ⟨h i,h j⟩⟩

theorem use_without (p : Projection G a b f) {D : List Pair}
    (l : admits (without D) s n)
    (h : ∀ e ∈ D, ¬ Present (G ⊔ edge a b) f e) : HasFold (G ⊔ edge a b) s n := by
  apply use_test p _ l
  exact fun e t u => List.mem_filter.mpr ⟨t,decide_eq_true fun v => h e v u⟩

end FracDenom.PlaneJump
