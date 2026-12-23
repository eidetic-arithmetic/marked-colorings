/-
Subdivide an exchange in prescribed amounts. Names in the
anchor may be removed and inserted during either part.
-/
import FracDenom.FanSteps

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k m i j x y : ℕ} {X A B : State Ω k}

theorem net (X A B : State Ω k) :
    #(X.val ∩ (B.val \ A.val)) + gap X B =
    #(X.val ∩ (A.val \ B.val)) + gap X A := by
  have u := remove X.val A.val (A.val ∩ B.val) inter_subset_left
  have v := remove X.val B.val (B.val ∩ A.val) inter_subset_left
  rw [show A.val \ (A.val ∩ B.val) = A.val \ B.val by ext; simp,← meet] at u
  rw [show B.val \ (B.val ∩ A.val) = B.val \ A.val by ext; simp,← meet,
    inter_comm B.val A.val] at v
  have := gap_add X B
  have := gap_add X A
  omega

theorem split (t : gap A B = (x+y)+(i+j)) (e : gap X A = gap X B+(x+i)) :
    ∃ C, gap A C = x+y ∧ gap C B = i+j ∧ gap X A = gap X C+x ∧ gap X C = gap X B+i := by
  let h := #(X.val ∩ (A.val \ B.val))
  have q := net X A B
  have u := card_le_card (inter_subset_right (s₁ := X.val) (s₂ := B.val \ A.val))
  rw [gap_count,gap_comm B A] at u
  obtain ⟨R,r,a,c⟩ := take_in (A := X.val) (S := A.val \ B.val)
    (a := min h y) (b := x+y) (by omega) (min_le_left _ _)
    (by rw [gap_count]; unfold h; omega)
  obtain ⟨P,p,b,d⟩ := take_in (A := X.val) (S := B.val \ A.val)
    (a := min h y + x) (b := x+y) (by omega) (by unfold h; omega)
    (by rw [gap_count,gap_comm B A]; unfold h; omega)
  obtain ⟨C,f,g⟩ := deal (A := A) (r.trans sdiff_subset) (diff_left p) a b
  have v := (between_iff ..).mp (f.back r p)
  have w := f.tally X
  have := gap_add X A
  have := gap_add X C
  rw [gap_comm B C] at v
  exact ⟨C,g,by omega,by omega,by omega⟩

variable {S T : M} {n : ℕ}

theorem Test.join (p : Test (amount S) n) (q : Test (amount T) i) :
    Test (amount (S ⊔ T)) (n+i+149) := by
  refine Scheme.edit ?_ (Scheme.node p (Scheme.turn q) Wide.path_rule)
  intro Ω _ _ k m hn hk X A B
  constructor
  · rintro ⟨C,⟨x,y,a,b,f,_⟩,⟨u,v,c,d,g,_⟩,h⟩
    change gap A B = gap A C + gap B C at h
    rw [gap_comm B C] at h
    exact ⟨x+u,y+v,AddSubmonoid.mem_sup.mpr ⟨_,a,_,c,rfl⟩,by omega,by omega,by simp⟩
  rintro ⟨x,y,f,e,t,v⟩
  obtain ⟨⟨u,a⟩,g,⟨i,j⟩,h,b⟩ := AddSubmonoid.mem_sup.mp f
  simp only [Prod.mk_add_mk,Prod.mk.injEq] at b
  have := v rfl
  obtain ⟨C,l,r,p,q⟩ := split (A := A) (B := B) (X := X)
    (x := u) (y := a) (i := i) (j := j) (by omega) (by omega)
  exact ⟨C,⟨u,a,g,p,l,fun _ => by omega⟩,⟨i,j,h,q,r,fun _ => by omega⟩,
    show gap A B = gap A C + gap B C by rw [gap_comm B C]; omega⟩

end FracDenom.Fan
