/-
The supply argument needs three copies only at index zero. One copy suffices at every larger index.
-/
import FracDenom.OrbitPair

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


structure Reserve (p : Band) (D : I → ℕ) (L : ℕ) : Prop where
  first : ∃ k, D k = 0
  choose : ∀ a, fold p a ≤ L → ∀ i j, D i = 0 → D j = 0 →
    ∃ k, D k = a ∧ i ≠ k ∧ j ≠ k

abbrev Index (p : Band) (L : ℕ) := Fin 3 ⊕ Fin ((L-p.m)/p.h)

def designation (p : Band) (L : ℕ) : Index p L → ℕ
  | .inl _ => 0
  | .inr j => j.val+1

theorem sufficient_stock (p : Band) (L : ℕ) : Reserve p (designation p L) L := by
  refine ⟨⟨.inl 0,rfl⟩,fun a ha i j hi hj => ?_⟩
  cases a with
  | zero =>
    have he : ∃ k : Fin 3, i ≠ Sum.inl k ∧ j ≠ Sum.inl k := by
      rcases i with x|x
      · rcases j with y|y
        · simpa only [ne_eq,Sum.inl.injEq] using
            (show ∀ x y : Fin 3, ∃ k, x ≠ k ∧ y ≠ k by decide) x y
        simp [designation] at hj
      simp [designation] at hi
    obtain ⟨u,hu,hw⟩ := he
    exact ⟨.inl u,rfl,hu,hw⟩
  | succ a =>
    have h : a+1 ≤ (L-p.m)/p.h := by
      rw [Nat.le_div_iff_mul_le p.left.den,mul_comm]
      unfold fold at ha
      omega
    let k : Index p L := .inr ⟨a,h⟩
    have hk : designation p L k = a+1 := rfl
    exact ⟨k,hk,fun he => by rw [he,hk] at hi; omega,fun he => by rw [he,hk] at hj; omega⟩

omit [DecidableEq I] in
theorem Reserve.included (w : Reserve p D L) (ha : fold p a ≤ L) : ∃ k, D k = a := by
  obtain ⟨i,hi⟩ := w.first
  obtain ⟨k,hk,-⟩ := w.choose a ha i i hi hi
  exact ⟨k,hk⟩

theorem primary (E : Finset ℕ) (hk : D k = a) (hs : s = fold p a) (hn : p.q*s < p.h*n) :
    Supply p D E s n (owe s k) := by
  have hm := single p D E k
  rw [hk,← hs,← budget_fold,← hs] at hm
  exact hm.weaken (fits.mpr hn) (fun _ => le_rfl)

end FracDenom.Orbit
