/-
A leaf on a critical pair gives a nonempty loopless relation.
No numerical description of this relation is needed.
-/
import FracDenom.LowLocal

open Finset SimpleGraph
namespace FracDenom.Low
open Swing Critical Interpolation Two

structure Active {n t : ℕ} (R : Palette n t → Palette n t → Prop) : Prop where
  symmetry : symmetricNames R
  loopless : ∀ x, ¬R x x
  nonempty : ∃ x y, R x y

variable {V : Type} {G : SimpleGraph V} {x y : V} {f : ℕ → ℕ} {t g d k : ℕ}

def read (G : SimpleGraph V) (x y : V) (f : ℕ → ℕ) (t : ℕ) : Binary f t :=
  fun X Y => PairSets (leaf G x) none (some y) t X.val Y.val

theorem active (h : Scale f k) (hf : HasFold G t (f t))
    (hx : ¬pairCount G x y t (f t) 0) : Active (read G x y f t) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro p X Y e
    have hu : Supports (leaf G x) (marks none (some y)) (marks X Y) := support_pair.mpr e
    exact support_pair.mp (supports_invariant _ _ _ _ _ hu p)
  · intro X e
    obtain ⟨Z,hz,hu⟩ := (leaf_lists ..).mp e
    have he := (pair_orbit ..).mp hu
    rw [disjoint_iff_inter_eq_empty.mp hz,card_empty] at he
    exact hx he
  obtain ⟨A,i,he,⟨u⟩⟩ := hf
  let w := u.relabel (Fintype.equivFinOfCardEq he)
  let X : Palette (f t) t := ⟨w.colors x,w.size _⟩
  obtain ⟨Z,hz,_⟩ := nearby (h.room t) (near_self X)
  exact ⟨Z,⟨w.colors y,w.size _⟩,(leaf_lists ..).mpr ⟨X,hz.symm,w,rfl,rfl⟩⟩

theorem inactive {s n : ℕ} (hn : 2*s ≤ n) (hu : pairCount G x y s n 0)
    (X : Bool → Palette n s) (hx : near (X false) (X true)) :
    Supports (leaf G x) (marks none (some y)) X := by
  obtain ⟨Z,hz,he⟩ := nearby hn hx
  refine support_pair.mpr ((leaf_lists ..).mpr ⟨Z,hz,(pair_orbit ..).mpr ?_⟩)
  rwa [disjoint_iff_inter_eq_empty.mp he,card_empty]

theorem signal (h : Scale f k) (hk : Price (bump f t)) :
    ∃ d A B : ℕ, ∀ g : ℕ, ∃ R : Binary f t, Active R ∧ Local f t g d (A*B^g) R := by
  classical
  obtain ⟨d,A,B,j⟩ := seed (h.larger hk (fun _ => Nat.le_add_right ..)) Empty
  refine ⟨d+1,A*B+1,B+1,fun g => ?_⟩
  obtain ⟨V,i,H,a,hh,ho,hf,hw⟩ := j (g+1)
  have hh' : f t < foldPrice H t := by
    have := hf (foldPrice.has H t)
    simpa [bump] using this
  obtain ⟨G,x,y,hg,hd,hm,hj,hu,hx⟩ := extract hh.connected (h.room t) hh'
  have hp : Place G x y (g+1) d := ⟨hg,hd,hm,DegLE.mono
    (le_sup_left.trans hj) hh.degree,hh.girth.trans (egirth_anti hj)⟩
  refine ⟨_,active h hu (fun e => hx ((pairCount.join_iff hd).mp e)),
    _,inferInstance,_,_,(frame_pair hp).leaf,?_,fun _ => support_pair,?_⟩
  · rw [Fintype.card_option,add_mul,one_mul]
    rw [pow_succ',← mul_assoc] at ho
    exact Nat.add_le_add (ho.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ B) _)))
      (Nat.succ_le_of_lt (by positivity))
  intro s n hn he X hy
  have hl : bump f t s ≤ n := by unfold bump; split <;> omega
  exact inactive ((h.room s).trans hn)
    ((pairCount.join_iff hd).mpr (restrict_fold hj (hw s n hl Empty.elim).has)) X hy

end FracDenom.Low
