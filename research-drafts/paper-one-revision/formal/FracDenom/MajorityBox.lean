/-
The three parts of a ball inside an arbitrary box.
-/
import FracDenom.MajorityShape

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}
variable [DecidableEq I] {X Y Z : Finset I} {a b c : I}

def box (X Y Z : Finset I) := X ×ˢ (Y ×ˢ Z)

def cone (X Y Z : Finset I) (a b c : I) :=
  box X {b} {c} ∪ (box {a} (Y.erase b) {c} ∪ box {a} {b} (Z.erase c))

theorem cone_card (hb : b ∈ Y) (hc : c ∈ Z) :
    (cone X Y Z a b c).card + 2 = X.card + Y.card + Z.card := by
  have h : Disjoint (box X {b} {c}) (box {a} (Y.erase b) {c} ∪ box {a} {b} (Z.erase c)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j,k⟩ hi
    simp only [box,mem_product,mem_singleton] at hi
    simp [box,hi.2.1,hi.2.2]
    grind
  have g : Disjoint (box {a} (Y.erase b) {c}) (box {a} {b} (Z.erase c)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j,k⟩ hi
    simp only [box,mem_product,mem_singleton] at hi
    simp [box,hi.2.2]
    grind
  unfold cone
  rw [card_union_of_disjoint h,card_union_of_disjoint g]
  simp only [box,card_product,card_singleton,one_mul,mul_one]
  have := card_erase_add_one hb
  have := card_erase_add_one hc
  omega

theorem cone_point (hx : x ∈ X) (hy : y ∈ Y) (hz : z ∈ Z) (h : Near a b c x y z) :
    (x,y,z) ∈ cone X Y Z a b c := by
  simp only [cone,box,mem_union,mem_product,mem_singleton,mem_erase]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hg : z = c <;> tauto
  · tauto
  · by_cases hg : y = b <;> tauto

theorem clip (hx : X.Nonempty) (u : I) :
    ∃ a ∈ X, ∀ x ∈ X, u = x → a = x := by
  by_cases h : u ∈ X
  · exact ⟨u,h,fun _ _ => id⟩
  exact ⟨hx.choose,hx.choose_spec,fun _ he e => (h (e ▸ he)).elim⟩

end FracDenom.Majority
