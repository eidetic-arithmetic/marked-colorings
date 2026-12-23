/-
Share the half-address indicators and signs across every row.
A separate alphabet B is available for tags and output bits.
-/
import FracDenom.RadixGrid
import FracDenom.BranchSelect

open Finset
namespace FracDenom.Radix
open Branch

variable {A B : Type} {n d s : ℕ}

abbrev Input (A B : Type) := (Bool × Bool × A) ⊕ B

def key (b : Bool) (i : A) : Input A B := .inl (b,false,i)
def mask (b : Bool) (i : A) : Input A B := .inl (b,true,i)

def part (b : Bool) (p : A × A) := if b then p.1 else p.2

namespace Grid

variable (G : Grid A n)

def Half (u : Input A B → Bool) (b : Bool) (i : A) :=
  (∀ j, u (key b j) = true ↔ i = j) ∧ (∀ l, u (mask b l) = true ↔ G.w l i = 1)

def At (u : Input A B → Bool) (i : Place n) :=
  ∀ b, G.Half u b (part b (G.order i))

def Legal (B : Type) : Rule (Input A B) := fun _ σ => ∀ x, ∃ i, G.At (σ x) i

theorem legal_iff (σ : Fin s → Input A B → Bool) :
    G.Legal B s σ ↔ ∀ b x, ∃ i, G.Half (σ x) b i := by
  constructor
  · intro h b x
    obtain ⟨i,hi⟩ := h x
    exact ⟨_,hi b⟩
  · intro h x
    obtain ⟨i,hi⟩ := h true x
    obtain ⟨j,hj⟩ := h false x
    refine ⟨G.order.symm (i,j),fun b => ?_⟩
    rw [G.order.apply_symm_apply]
    cases b
    · exact hj
    · exact hi

def write [DecidableEq A] (i : Place n) (extra : B → Bool) : Input A B → Bool
  | .inl (b,false,j) => decide (part b (G.order i) = j)
  | .inl (b,true,l) => decide (G.w l (part b (G.order i)) = 1)
  | .inr j => extra j

theorem here [DecidableEq A] (i : Place n) (extra : B → Bool) : G.At (G.write i extra) i := by
  intro b
  simp [Half,write,key,mask]

def enforce (B : Type) (b : Bool) (i l : A) : Test (Input A B) := fun u =>
  u (key b i) = true → (u (mask b l) = true ↔ G.w l i = 1)

theorem local_enforce (B : Type) (b : Bool) (i l : A) :
    Local 2 (G.enforce B b i l) :=
  (variable_bit (key b i) true).pair (F := fun p q => p → (q ↔ G.w l i = 1))
    (variable_bit (mask b l) true)

theorem half_iff (b : Bool) (σ : Fin s → Input A B → Bool) :
    (∀ x, ∃! i, σ x (key b i) = true) ∧ (∀ i l x, G.enforce B b i l (σ x)) ↔
      ∀ x, ∃ i, G.Half (σ x) b i := by
  constructor
  · rintro ⟨h,k⟩ x
    obtain ⟨i,hi,hu⟩ := h x
    exact ⟨i,fun j => ⟨fun hj => (hu j hj).symm,by rintro rfl; exact hi⟩,
      fun l => k i l x hi⟩
  · intro h
    constructor
    · intro x
      obtain ⟨i,hi⟩ := h x
      exact ⟨i,(hi.1 i).mpr rfl,fun j hj => ((hi.1 j).mp hj).symm⟩
    · intro i l x hx
      obtain ⟨j,hj⟩ := h x
      rw [← (hj.1 i).mp hx]
      exact hj.2 l

variable [Fintype A]

def halfCost (d m : ℕ) := oneCost d m + m*(m*budget d)

theorem check_half (B : Type) (hd : 2 ≤ d) (b : Bool) :
    Compiles d (halfCost d (Fintype.card A))
      (fun s (σ : Fin s → Input A B → Bool) => ∀ x, ∃ i, G.Half (σ x) b i) := by
  have h := exactly_one (W := Input A B) (key b) hd
  have k : Compiles d (Fintype.card A*(Fintype.card A*budget d))
      (fun s (σ : Fin s → Input A B → Bool) => ∀ i l x, G.enforce B b i l (σ x)) :=
    Compiles.group (Q := fun i _ σ => ∀ l x, G.enforce B b i l (σ x))
      (fun i => Compiles.group (Q := fun l _ σ => ∀ x, G.enforce B b i l (σ x))
        fun l => ((G.local_enforce B b i l).small hd).every)
  exact (h.both k).iff fun _ σ => G.half_iff b σ

theorem check (B : Type) (hd : 2 ≤ d) :
    Compiles d (2*halfCost d (Fintype.card A)) (G.Legal B) := by
  rw [← Fintype.card_bool]
  refine (Compiles.group (Q := fun b _ σ => ∀ x, ∃ i, G.Half (σ x) b i)
    (G.check_half B hd)).iff ?_
  exact fun _ σ => (G.legal_iff σ).symm

end Grid
end FracDenom.Radix
