/-
One test at a single fold. An allowance of s at every
other fold makes the critical component transparent there.
-/
import FracDenom.CriticalCopy

open SimpleGraph Finset
namespace FracDenom.Critical
open Girth Swing

variable {f r : ℕ → ℕ} {t L p : ℕ} {E : Finset ℕ}

theorem isolate (h : Cost (fun s _ => r s)) (hb : 2*t ≤ f t) (ht : r t = f t+1)
    (he : ∀ s, s ≠ t → r s+s ≤ f s) : Builds f (fun _ => 0) {t} := by
  classical
  obtain ⟨D,A,B,hh⟩ := copied h
  refine ⟨D,A,B,fun g => ?_⟩
  obtain ⟨V,i,H,u,v,hp,hv,hH,_⟩ := hh g
  obtain ⟨G,x,y,hc,hd,hm,hg,hf,hx⟩ := extract hp.connected hb (by rw [hH,ht]; omega)
  have hs : G ≤ H := le_sup_left.trans hg
  have free (s : ℕ) (h : s ≠ t) (z : ℕ) (hz : z ≤ s) : pairCount G x y s (f s) z :=
    arbitrary hd hm (restrict_fold hs (foldPrice.has H s)) (by rw [hH]; exact he _ h) z hz
  refine ⟨V,i,G,x,y,⟨hc,hd,hm,DegLE.mono hs hp.degree,hp.lower.trans (egirth_anti hg)⟩,hv,
    fun _ _ _ _ => Nat.zero_le _,?_,fun s h => free s (mt mem_singleton.mpr h),?_,?_⟩
  · intro s
    rcases eq_or_ne s t with rfl|hn
    · obtain ⟨Ω,j,hw,⟨w⟩⟩ := hf
      exact ⟨w.joint x y,Ω,j,inferInstance,w,hw,fun _ => rfl⟩
    exact ⟨0,free s hn 0 (Nat.zero_le _)⟩
  · intro s h
    obtain rfl := mem_singleton.mp h
    exact fun hu => hx ((pairCount.join_iff hd).mp hu)
  intro s
  rcases eq_or_ne s t with rfl|hn
  · apply (pairCount.join_iff hd).mpr
    exact restrict_fold hg (foldPrice.le.mp (by rw [hH,ht]))
  exact Occurs.pad (free s hn 0 (Nat.zero_le _)) (Nat.le_succ _)

theorem assemble (h : Cost (fun s _ => f s))
    (hk : ∀ t ∈ E, Builds f (fun _ => 0) {t}) : Builds f f E := by
  induction E using Finset.induction with
  | empty => exact blank h
  | insert t T ht ih =>
    have hv := ih (fun _ hs => hk _ (mem_insert_of_mem hs))
    rw [show insert t T = T ∪ {t} by ext; simp]
    exact hv.paste (hk t (mem_insert_self ..)) (disjoint_singleton_right.mpr ht)

end FracDenom.Critical
