/-
Addition of palettes preserves every marked count. An interval of complete
freedom can be used repeatedly, with one new symbol for each piece.
-/
import FracDenom.Horizon

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V I A B : Type} {G : SimpleGraph V} {a : V} {b : I → V}
    {s t m n L : ℕ} {x y : I → ℕ}

def Fold.sum (f : Fold G A s) (g : Fold G B t) : Fold G (A ⊕ B) (s+t) where
  colors v := (f.colors v).disjSum (g.colors v)
  size v := by simp [f.size,g.size]
  separate v w e := by
    rw [Finset.disjoint_left]
    rintro (i | i) hi hj
    · exact Finset.disjoint_left.mp (f.separate e)
        (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
    · exact Finset.disjoint_left.mp (g.separate e)
        (Finset.inr_mem_disjSum.mp hi) (Finset.inr_mem_disjSum.mp hj)

lemma Fold.sum_joint [DecidableEq A] [DecidableEq B] (f : Fold G A s) (g : Fold G B t)
    (v w : V) : (f.sum g).joint v w = f.joint v w + g.joint v w := by
  unfold joint
  rw [← Finset.card_disjSum]
  congr 1; ext i; cases i <;> simp [sum]

lemma Occurs.add (h : Occurs G a b s m x) (k : Occurs G a b t n y) :
    Occurs G a b (s+t) (m+n) (x+y) := by
  obtain ⟨A,j,d,f,hA,hf⟩ := h
  obtain ⟨B,k,e,g,hB,hg⟩ := k
  exact ⟨_,inferInstance,inferInstance,f.sum g,by simp [hA,hB],
    fun i => by rw [Fold.sum_joint,hf,hg]; rfl⟩

lemma Occurs.zero : Occurs G a b 0 0 0 :=
  ⟨Empty,inferInstance,inferInstance,⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩,
    by simp,fun _ => rfl⟩

lemma OpenBox.pieces (h : OpenBox G a b L) (d : ℕ) (ht : t ≤ d * L)
    (y : I → ℕ) (hy : ∀ i, y i ≤ t) :
    ∃ n ≤ 3*t+d, Occurs G a b t n y := by
  induction d generalizing t y with
  | zero =>
    have he : t = 0 := by omega
    have hz : y = 0 := funext fun i => Nat.eq_zero_of_le_zero ((hy i).trans_eq he)
    subst t y
    exact ⟨0,by simp,Occurs.zero⟩
  | succ d ih =>
    rw [Nat.succ_mul] at ht
    by_cases hs : t ≤ d * L
    · obtain ⟨n,hn,hf⟩ := ih hs y hy
      exact ⟨n,by omega,hf⟩
    let k := min t L
    let z := fun i => min (y i) k
    have hk : 1 ≤ k := by unfold k; omega
    have hw := h k hk (min_le_right _ _) z (fun _ => min_le_right _ _)
    obtain ⟨n,hn,hf⟩ := ih (t := t-k) (by unfold k; omega) (y-z)
      (fun i => by have := hy i; simp only [Pi.sub_apply,z]; omega)
    have he : (y-z)+z = y := funext fun i =>
      Nat.sub_add_cancel (min_le_left (y i) k)
    have ha := hf.add hw
    rw [he,Nat.sub_add_cancel (show k ≤ t from min_le_left _ _)] at ha
    exact ⟨_,by unfold k at *; omega,ha⟩

theorem OpenBox.extend (h : OpenBox G a b L) (hs : Occurs G a b s (3*s) x)
    (ht : t ≤ n * L) (hy : ∀ i, x i ≤ y i ∧ y i ≤ x i + t) :
    ∃ k ≤ 3*(s+t)+n, Occurs G a b (s+t) k y := by
  obtain ⟨m,hm,hf⟩ := h.pieces n ht (y-x)
    (fun i => by have := hy i; simp only [Pi.sub_apply]; omega)
  have he : x+(y-x) = y := funext fun i => Nat.add_sub_of_le (hy i).1
  exact ⟨3*s+m,by omega,he ▸ hs.add hf⟩

end FracDenom
