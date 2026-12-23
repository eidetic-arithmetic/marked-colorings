/-
A cover which changes any tight fold must be the single
increase at one positive atom. No later prices can move with it.
-/
import FracDenom.SpliceEdge
import FracDenom.MixedAtom

open SimpleGraph
namespace FracDenom.Splice
open Swing Interpolation Mixed Atoms

variable {p k t : ℕ} {f h : ℕ → ℕ}

theorem base (hf : Price f) (hp : 3 ≤ f 1) : ∃ p k, Base f p k := by
  classical
  obtain ⟨V,i,G,hg⟩ := hf
  have he : f = foldPrice G := (funext hg).symm
  subst f
  have hf : Price (foldPrice G) := ⟨V,i,G,fun _ => rfl⟩
  obtain ⟨q,hq,ht,_⟩ := small_tight_fold G
  obtain ⟨p,k,d,hr,he,hv⟩ := reduce hq (Low.strict hf hp q hq)
  have hd : 0 < d := Nat.pos_of_mul_pos_left (he ▸ hq : 0 < k*d)
  refine ⟨p,k,hr,hf,fun s => ?_,q,hq,?_⟩
  · have hl := (foldPrice.series G).mult_le q s
    rw [mul_comm q s,foldPrice.mult ht,mul_comm s (foldPrice G q),hv,he,
      mul_right_comm p,mul_right_comm k] at hl
    exact Nat.le_of_mul_le_mul_right hl hd
  rw [hv,he,mul_left_comm]

theorem bump_cover (hf : Price f) (ht : Price (bump f t)) : Covers f (bump f t) := by
  refine ⟨hf,ht,⟨fun s => Nat.le_add_right ..,fun h => ?_⟩,fun u _ hl hu => ?_⟩
  · simpa [bump] using h t
  have he (s : ℕ) (hs : s ≠ t) : u s = f s :=
    (show u s ≤ f s by simpa [bump,hs] using hu s).antisymm (hl s)
  rcases (hl t).eq_or_lt with e|e
  · exact Or.inl (funext fun s => if hs : s = t then hs.symm ▸ e.symm else he s hs)
  right
  funext s
  rcases eq_or_ne s t with rfl|h
  · exact (hu _).antisymm (by simpa [bump] using e)
  simp [bump,h,he _ h]

theorem lost (b : Base f p k) (hh : Price h) (he : f ≤ h)
    (ht : ∃ s ∈ b.tight, f s < h s) : ∃ t, 0 < t ∧ Atom b.tight t ∧ bump f t ≤ h := by
  classical
  let t := Nat.find ht
  have hs : t ∈ b.tight ∧ f t < h t := Nat.find_spec ht
  have hz : h 0 = 0 := by
    obtain ⟨V,i,G,hg⟩ := hh
    exact (hg _).symm.trans (foldPrice.series G).zero
  have hp : 0 < t := Nat.pos_of_ne_zero fun e => by
    have := hs.2; rw [e,hz] at this; omega
  refine ⟨t,hp,⟨hs.1,?_⟩,fun s => ?_⟩
  · intro a ha c hc e
    by_contra! hne
    have eq (s : ℕ) (hu : s ∈ b.tight) (hw : s < t) : h s = f s :=
      (le_of_not_gt (fun h' => (Nat.find_min ht hw) ⟨hu,h'⟩)).antisymm (he _)
    have hm := hs.2.trans_le (show h t ≤ f a+f c by
      rw [← e,← eq a ha (by omega),← eq c hc (by omega)]; exact hh.subadd _ _)
    have hv := Nat.mul_lt_mul_of_pos_left hm b.den
    rw [← b.on.mp hs.1,mul_add,← b.on.mp ha,← b.on.mp hc,← mul_add,e] at hv
    exact lt_irrefl _ hv
  by_cases e : s = t
  · subst s; simpa [bump] using hs.2
  simpa [bump,e] using he s

theorem Covers.tight (w : Covers f h) (b : Base f p k) (ht : ∃ s ∈ b.tight, f s < h s) :
    ∃ t, 0 < t ∧ Atom b.tight t ∧ h = bump f t := by
  obtain ⟨t,ht,ha,hl⟩ := lost b w.high w.strict.le ht
  have hu := bump_cover b.price (Mixed.delete b ht ha)
  exact ⟨t,ht,ha,((w.gap _ hu.high hu.strict.le hl).resolve_left hu.strict.ne').symm⟩

end FracDenom.Splice
