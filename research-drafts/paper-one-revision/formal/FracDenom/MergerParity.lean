/-
For three rows the common parity is forced by the number of marks.
-/
import FracDenom.MergerPositions

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type}
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable {M N : Marks X I}


variable [Fintype I]

theorem forced (hc : Fintype.card I = 3) {e : ℕ}
    (h : ∀ i, occurrences M f i % 2 = e) : M.src.card % 2 = e := by
  have he : M.src.card = ∑ i, occurrences M f i :=
    card_eq_sum_card_fiberwise (s:=M.src) (f:=place M f) (t:=univ) (fun _ _ => mem_univ _)
  have p (A : Finset I) : (∑ i ∈ A, occurrences M f i) % 2 = A.card*e % 2 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul]
      have := h i
      omega
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have := h (Classical.arbitrary I)
  rw [he,p,card_univ,hc]
  omega

variable [Fintype X] {A : X → Option I}

omit [Fintype I] in
theorem together_iff (he : M.src = support A) (ha : ∀ i,
    pile A f i = M.src.filter (fun x => place M f x = i)) :
    Together A f ↔ SameRow M f := by
  unfold Together SameRow
  rw [← he]
  apply exists_congr
  intro i
  rw [ha]
  exact ⟨fun h x hx => (mem_filter.mp (h hx)).2,fun h x hx => mem_filter.mpr ⟨hx,h x hx⟩⟩

theorem parity_iff {e : ℕ} (hc : Fintype.card I = 3)
    (ha : ∀ g i, pile A g i = M.src.filter (fun x => place M g x = i))
    (h : Balanced A e g) : Balanced A e f ↔ Evenly M f := by
  have he := forced (M:=M) (f:=g) (e:=e) hc fun i => by
    unfold occurrences
    rw [← ha]
    exact h i
  unfold Witness.Balanced Evenly occurrences
  simp only [ha,he]

end FracDenom.Merger
