/-
Nonnegative solutions of binary equations with an arbitrary
number of fixed block sums. Only the number of binary equations
enters the bound for the common denominator.
-/
import FracDenom.BlockClear

open Finset
namespace FracDenom.Blocks
noncomputable section
open Classical LPBasis

variable {C B U : Type} [Fintype C] [Fintype B] [DecidableEq B] [Fintype U]
    {l : C → B} {o : B} {z : B → ℕ} {x : C → ℝ} {A : U → C → ℤ} {r : U → ℤ}

def target (o : B) (r : U → ℤ) (z : B → ℕ) : U ⊕ B → ℤ :=
  Sum.elim r (fun b => if b = o then 0 else (z b:ℤ))

def price (l : C → B) (o : B) (j : C) : ℤ := if l j = o then 1 else 0

omit [Fintype B] [Fintype U] in
theorem equations : Feas (rows l o A) (target o r z) x ↔ Feas A r x ∧ Fixed l o z x := by
  have he (b : B) (hb : b ≠ o) :
      ∑ j, (rows l o A (.inr b) j:ℝ)*x j = (target o r z (.inr b):ℝ) ↔
        ∑ j ∈ univ.filter (fun j => l j = b), x j = z b := by
    simp [rows,target,block,hb,sum_filter]
  constructor
  · intro h
    exact ⟨⟨h.1,fun i => h.2 (.inl i)⟩,fun b hb => (he b hb).mp (h.2 (.inr b))⟩
  · rintro ⟨ha,h⟩
    refine ⟨ha.1,?_⟩
    rintro (i|b)
    · exact ha.2 i
    by_cases hb : b = o
    · simp [rows,target,block,hb]
    exact (he b hb).mpr (h _ hb)

omit [Fintype B] in
theorem price_eq : obj (price l o) x = ∑ j ∈ univ.filter (fun j => l j = o), x j := by
  simp [obj,price,sum_filter]

theorem reduced (he : Fixed l o z x) (hx : Feas A r x)
    (ha : ∀ i j, A i j = 0 ∨ A i j = 1) (hr : Rigid (rows l o A) x) :
    (supp x).card ≤ (used o z).card + Fintype.card U ∧
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card U) ∧ Clears q x := by
  let S := {j // x j ≠ 0}
  let D (i : U) (j : S) := A i j
  let v (j : S) := x j
  let g (j : S) := l j
  have hp (j : S) : 0 < v j := lt_of_le_of_ne (hx.1 j) j.property.symm
  have hh : Fixed g o z v := by
    intro b hb
    rw [← he b hb,sum_filter,sum_filter]
    exact sum_supp (x := x) (fun j => if l j = b then x j else 0) (fun j hj => by simp [hj])
  have hy : Feas D r v := by
    refine ⟨fun j => (hp j).le,fun i => ?_⟩
    exact (sum_supp (x := x) (fun j => (A i j:ℝ)*x j) (fun j hj => by simp [hj])).trans
      (hx.2 i)
  have hs : Submodule.span ℝ (Set.range fun (i : U ⊕ B) (j : S) =>
        (rows g o D i j : ℝ)) = ⊤ := by
    have hm : (fun (i : U ⊕ B) (j : S) => (rows g o D i j : ℝ)) =
        fun (i : U ⊕ B) (j : S) => (rows l o A i j.val : ℝ) := by
      funext i j; cases i <;> rfl
    rw [hm]; exact hr.span
  obtain ⟨hb,q,hq,hq',hc⟩ := clear hh hp (fun _ _ => ha _ _) hy hs
  refine ⟨by simpa [S,supp,Fintype.card_subtype] using hb,q,hq,hq',fun j => ?_⟩
  by_cases hj : x j = 0
  · exact ⟨0,by simp [hj]⟩
  exact hc ⟨j,hj⟩

theorem compress (he : Fixed l o z x) (hx : Feas A r x) (ha : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ∃ y, Fixed l o z y ∧ Feas A r y ∧ (∀ j, x j = 0 → y j = 0) ∧
      (∑ j ∈ univ.filter (fun j => l j = o), y j) ≤ ∑ j ∈ univ.filter (fun j => l j = o), x j ∧
      (supp y).card ≤ (used o z).card + Fintype.card U ∧
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card U) ∧ Clears q y := by
  have hc (j) : 0 ≤ price l o j := by unfold price; split <;> simp
  obtain ⟨y,hy,hcost,hsub,hr⟩ := prune hc (equations.mpr ⟨hx,he⟩)
  obtain ⟨hv,hf⟩ := equations.mp hy
  rw [price_eq,price_eq] at hcost
  exact ⟨y,hf,hv,hsub,hcost,reduced hf hv ha hr⟩

end
end FracDenom.Blocks
