/-
Families of rows under two separated exchanges. A tag specifies
both a coordinate and a letter in its alphabet.
-/
import FracDenom.WindowsBasic

open Finset
namespace FracDenom.Stars
open Windows

abbrev Tag {I : Type} (n : I → ℕ) := Σ i, Fin (n i)

variable {I : Type} {n k : I → ℕ} {q r : Tag n}
    {X Y Z U : Row n} {F G : Row n → Prop} {x y a b : Letter n}

def Room (n k : I → ℕ) := ∀ i, 2 ≤ k i ∧ 2*k i+2 ≤ n i
def Has (q : Tag n) (X : Row n) := q.2 ∈ X q.1
def Only (q : Tag n) (X Y : Row n) := ∀ r, Has r X → Has r Y → r = q
def Single (q : Tag n) (X Y : Row n) := Has q X ∧ Has q Y ∧ Only q X Y
def Cross (k : I → ℕ) (F G : Row n → Prop) :=
  ∀ ⦃X Y⦄, Valid k X → Valid k Y → F X → G Y → ∃ q, Has q X ∧ Has q Y
def Stable (k : I → ℕ) (F : Row n → Prop) :=
  ∀ ⦃X Y Z x y a b⦄, Valid k X → F X → Move x y X Y → Move a b X Z →
    Sep x a → Sep y b → F Y ∨ F Z
def Full (k : I → ℕ) (F : Row n → Prop) (q : Tag n) :=
  ∀ ⦃X⦄, Valid k X → Has q X → F X
def Star (k : I → ℕ) (F : Row n → Prop) (q : Tag n) :=
  ∀ ⦃X⦄, Valid k X → (F X ↔ Has q X)

theorem Single.flip (e : Single q X Y) : Single q Y X :=
  ⟨e.2.1,e.1,fun r h₁ h₂ => e.2.2 r h₂ h₁⟩

theorem Cross.flip (e : Cross k F G) : Cross k G F := by
  intro X Y hx hy f g
  obtain ⟨q,h₁,h₂⟩ := e hy hx g f
  exact ⟨q,h₂,h₁⟩

theorem valid (e : Move x y X Y) (h : Valid k X) : Valid k Y :=
  fun i => (Farey.changed (e i)).trans (h i)

theorem removing (e : Move x y X Y) (h : Away y Z)
    (hu : Has q Y) (hv : Has q Z) : Has q X ∧ q.2 ≠ x q.1 :=
  let u := ((e q.1).entry q.2).mp hu |>.resolve_left (fun he => h _ (he ▸ (show q.2 ∈ Z q.1 from hv)))
  ⟨u.2,u.1⟩

theorem avoid {p : ℕ} {A : Finset (Fin p)} (h : A.card+2 ≤ p) (z : Fin p) :
    ∃ a, a ∉ A ∧ a ≠ z := by
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert z A).card < univ.card by
      rw [card_univ,Fintype.card_fin]; have := card_insert_le z A; omega)
  simp only [mem_insert,not_or] at ha
  exact ⟨a,ha.2,ha.1⟩

theorem spare (m : Room n k) (u : Valid k X) (v : Valid k Y)
    (a : Letter n) : ∃ b, Away b X ∧ Away b Y ∧ Sep b a := by
  choose b hb he using fun i => avoid (A := X i ∪ Y i) (by
    have := card_union_le (X i) (Y i)
    have := (m i).2
    have := u i; have := v i; omega) (a i)
  exact ⟨b,fun i h => hb i (mem_union_left _ h),fun i h => hb i (mem_union_right _ h),he⟩

end FracDenom.Stars
