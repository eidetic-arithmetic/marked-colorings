/-
A fixed-length chain upgrades the local equality test to a
test that is completely inactive at every other budget.
An additional leaf converts equality to disjointness.
-/
import FracDenom.LowWalk

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Swing Two

variable {f : ℕ → ℕ} {k t : ℕ}

structure Input (f : ℕ → ℕ) (k t : ℕ) : Prop extends Scale f k where
  raised : Price (bump f t)

theorem Input.pos_fold (h : Input f k t) : 0 < t := by
  by_contra! he
  obtain ⟨V,i,G,hu,_⟩ := Erasure.gap h.raised
  rw [Nat.eq_zero_of_le_zero he,(foldPrice.series G).zero] at hu
  omega

theorem Input.equality (h : Input f k t) : Viable f t (binary Eq) := by
  obtain ⟨d,a,b,hb⟩ := seed h.toScale (Fin (k+1))
  obtain ⟨e,A,B,hk⟩ := local_supply h.toScale h.pos_fold h.raised
  let w := Fintype.card (Fin (k+1) × Fin (k+1))
  refine ⟨d+w*e,a+w*(A*B),max b B,fun g => ?_⟩
  have ha : FreeAt f (Fin (k+1)) g d (a*b^g) := hb g
  obtain ⟨V,i,G,q,hg,hv,hf,hu,hw⟩ :=
    system ha (hk (g+1)) step (fun _ => Nat.succ_ne_self _)
  refine ⟨V,i,G,_,hg.thin (ends_inj h.pos),hv.trans (merge_size ..),hf,?_,?_⟩
  · intro X
    simp only [supports_thin,hu,constant]
  intro s n hn ht X
  obtain ⟨Y,hy,he⟩ := between h.toScale hn X
  exact supports_thin.mpr ⟨Y,hw hn ht _ hy,he⟩

theorem Input.disjoint (h : Input f k t) : Viable f t (binary separate) := by
  obtain ⟨d,A,B,k⟩ := h.equality
  refine ⟨d+1,A+1,B+1,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,ho,hf,j⟩ := k g
  refine ⟨_,inferInstance,_,_,hg.leaf,?_,?_,?_,?_⟩
  · rw [Fintype.card_option,add_mul,one_mul]
    exact Nat.add_le_add (ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)))
      (Nat.succ_le_of_lt (by positivity))
  · rintro s n ⟨Ω,l,he,⟨u⟩⟩
    exact hf ⟨Ω,l,he,⟨u.pull some (fun _ _ e => old.mpr e)⟩⟩
  · intro X
    rw [support_pair]
    change PairSets (leaf G (a false)) none (some (a true)) t _ _ ↔ _
    rw [leaf_lists]
    constructor
    · rintro ⟨Z,hz,hu⟩
      have hh : Supports G a (marks Z (X true)) := support_pair.mpr hu
      have he : Z = X true := (j.atPrice _).mp hh
      subst Z
      exact hz.symm
    exact fun he => ⟨X true,Disjoint.symm he,support_pair.mp
      ((j.atPrice (fun _ => X true)).mpr rfl)⟩
  intro s n hn ht X
  obtain ⟨Z,hz,_⟩ := nearby ((h.room s).trans hn) (near_self (X false))
  exact support_pair.mpr ((leaf_lists ..).mpr
    ⟨Z,hz,support_pair.mp (j.other hn ht (marks Z (X true)))⟩)

end FracDenom.Low
