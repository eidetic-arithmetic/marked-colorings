/-
A test for disjointness at just one fold. All intervening
vertices can be assigned freely at the other price minima
and at one spare symbol.
-/
import FracDenom.TableEquality

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing Two

variable {V : Type} {G : SimpleGraph V} {a : Bool → V} {f : ℕ → ℕ} {t n : ℕ}

def separate (X Y : Palette n t) := Disjoint X.val Y.val

theorem Test.edge (h : Test G a f t (binary Eq)) (b : Basis f) :
    Test (leaf G (a false)) (marks none (some (a true))) f t (binary separate) := by
  constructor
  · intro X
    rw [support_pair]
    change PairSets (leaf G (a false)) none (some (a true)) t _ _ ↔ _
    rw [leaf_lists]
    constructor
    · rintro ⟨Z,hz,hu⟩
      have hh : Supports G a (marks Z (X true)) := support_pair.mpr hu
      have he : Z = X true := (h.atPrice _).mp hh
      subst Z
      exact hz.symm
    intro e
    exact ⟨X true,Disjoint.symm e,support_pair.mp ((h.atPrice (fun _ => X true)).mpr rfl)⟩
  intro s n hn ht X
  rw [support_pair]
  change PairSets (leaf G (a false)) none (some (a true)) s _ _
  rw [leaf_lists]
  obtain ⟨Z,hz,_⟩ := spare ((b.room s).trans hn) (X false) (X true)
  exact ⟨Z,hz,support_pair.mp (h.other hn ht (marks Z (X true)))⟩

theorem Rich.disjoint (h : Rich f t) : Viable f t (binary separate) := by
  obtain ⟨d,A,B,k⟩ := h.equality
  refine ⟨d+1,A+1,B+1,fun g => ?_⟩
  obtain ⟨V,i,G,a,hg,ho,hf,j⟩ := k g
  refine ⟨_,inferInstance,_,_,hg.leaf,?_,?_,j.edge h.toBasis⟩
  · rw [Fintype.card_option,add_mul,one_mul]
    exact Nat.add_le_add (ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)))
      (Nat.succ_le_of_lt (by positivity))
  rintro s n ⟨Ω,l,he,⟨u⟩⟩
  exact hf ⟨Ω,l,he,⟨u.pull some (fun _ _ e => old.mpr e)⟩⟩

end FracDenom.Interpolation
