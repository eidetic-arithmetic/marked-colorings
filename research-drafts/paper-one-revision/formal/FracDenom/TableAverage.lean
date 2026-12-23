/-
An endomorphism has the same inverse size at every largest
independent set as the identity. This remains true after any
permutation of the underlying names.
-/
import FracDenom.TableAction

open Finset
namespace FracDenom.Interpolation
variable {n t : ℕ}

def respects {K : Type} (R : K → K → Prop) (f : K → K) :=
  ∀ X Y, R X Y → R (f X) (f Y)

def symmetricNames (R : Palette n t → Palette n t → Prop) :=
  ∀ p : Equiv.Perm (Fin n), respects R (permute p)

def freeOf {K : Type} (R : K → K → Prop) (M : Finset K) :=
  ∀ X ∈ M, ∀ Y ∈ M, ¬ R X Y

def largest {K : Type} (R : K → K → Prop) (M : Finset K) :=
  freeOf R M ∧ ∀ S, freeOf R S → S.card ≤ M.card

theorem permute_mul (p q : Equiv.Perm (Fin n)) (X : Palette n t) :
    permute (p*q) X = permute p (permute q X) := by
  apply Subtype.ext
  simp only [permute,map_map]
  rfl

theorem sum_permute (w : Palette n t → ℕ) (X Y : Palette n t) :
    ∑ p : Equiv.Perm (Fin n), w (permute p X) =
    ∑ p : Equiv.Perm (Fin n), w (permute p Y) := by
  obtain ⟨q,rfl⟩ := transitive Y X
  exact Fintype.sum_equiv (Equiv.mulRight q) _ _ fun p => congrArg w (permute_mul p q Y).symm

variable {R : Palette n t → Palette n t → Prop} {M : Finset (Palette n t)}
  {f : Palette n t → Palette n t}

theorem inverse_at (h : symmetricNames R) (hf : respects R f) (hm : largest R M)
    (p : Equiv.Perm (Fin n)) :
    (∑ X, if permute p (f X) ∈ M then 1 else 0) = M.card := by
  let w (X : Palette n t) : ℕ := if X ∈ M then 1 else 0
  let q (e : Equiv.Perm (Fin n)) := ∑ X, w (permute e (f X))
  have hq (e : Equiv.Perm (Fin n)) (_ : e ∈ univ) : q e ≤ M.card := by
    have hl : freeOf R (univ.filter (fun X => permute e (f X) ∈ M)) := by
      intro X hx Y hy hu
      exact hm.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 (h e _ _ (hf _ _ hu))
    simpa only [q,w,← sum_filter,sum_const,smul_eq_mul,mul_one] using hm.2 _ hl
  have hi (e : Equiv.Perm (Fin n)) : (∑ X, w (permute e X)) = M.card := by
    let v : Equiv.Perm (Palette n t) :=
      ⟨permute e, permute e⁻¹,
        fun X => by rw [← permute_mul,inv_mul_cancel]; exact Subtype.ext map_refl,
        fun X => by rw [← permute_mul,mul_inv_cancel]; exact Subtype.ext map_refl⟩
    rw [Fintype.sum_equiv v (fun X => w (permute e X)) w (fun _ => rfl)]
    simp [w]
  apply (sum_eq_sum_iff_of_le hq).mp _ p (mem_univ _)
  unfold q
  rw [sum_comm]
  calc
    _ = ∑ X, ∑ e : Equiv.Perm (Fin n), w (permute e X) :=
      sum_congr rfl (fun X _ => sum_permute w _ _)
    _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => hi _)

end FracDenom.Interpolation
