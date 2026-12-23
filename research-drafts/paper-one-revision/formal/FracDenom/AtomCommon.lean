/-
A simultaneous recurrence for finite families with possibly
different vertex types. A single multiple can serve both as
the period and as the cutoff.
-/
import FracDenom.ChangesSchedule
import FracDenom.SeriesFold

open SimpleGraph Finset
namespace FracDenom.Swing

variable {I : Type} [Fintype I] {V : I → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem simultaneous (G : ∀ i, SimpleGraph (V i)) :
    ∃ p > 0, ∀ i, TightFold (G i) p ∧
      Shifts (foldPrice (G i)) p p (foldPrice (G i) p) := by
  classical
  have hs (i) : ∃ n > 0, TightFold (G i) n := by
    obtain ⟨n,hn,ht,_⟩ := small_tight_fold (G i)
    exact ⟨n,hn,ht⟩
  choose d hd ht using hs
  let q := ∏ i, d i
  have hq : 0 < q := prod_pos (fun i _ => hd i)
  have hh (i) : TightFold (G i) q := by
    have he : d i ∣ q := dvd_prod_of_mem d (mem_univ i)
    obtain ⟨k,hk⟩ := he
    rw [hk,mul_comm]
    exact (ht i).times _
  choose t hw using fun i => shift (hh i) hq
  let m := univ.sup t + 1
  refine ⟨m*q,Nat.mul_pos (Nat.succ_pos _) hq,fun i =>
    ⟨(hh i).times _,Changes.at_multiple (hh i) (hw i) ?_⟩⟩
  exact (le_sup (f := t) (mem_univ i)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right m hq))

theorem Price.linear (c : ℕ) : Price (fun s => c*s) := by
  induction c with
  | zero => simpa using Price.zero
  | succ c ih => simpa only [Nat.succ_mul] using ih.add Price.one

variable {f g : ℕ → ℕ}

theorem Price.maximum (h : Price f) (k : Price g) :
    Price (fun s => max (f s) (g s)) := by
  classical
  obtain ⟨X,i,G,u⟩ := h
  obtain ⟨Y,j,H,v⟩ := k
  cases isEmpty_or_nonempty X with
  | inl hx =>
    exact ⟨Y,j,H,fun s => by
      have he : f s ≤ 0 := (u s).symm.trans_le (by simpa using (HasFold.each G s).bound)
      dsimp only; rw [v,max_eq_right (le_trans he (Nat.zero_le _))]⟩
  | inr he =>
    obtain ⟨x⟩ := he
    cases isEmpty_or_nonempty Y with
    | inl hy =>
      exact ⟨X,i,G,fun s => by
        have he : g s ≤ 0 := (v s).symm.trans_le (by simpa using (HasFold.each H s).bound)
        dsimp only; rw [u,max_eq_left (le_trans he (Nat.zero_le _))]⟩
    | inr he =>
      obtain ⟨y⟩ := he
      exact ⟨_,inferInstance,Series.graph G H x y,fun s => by rw [Series.price,u,v]⟩

theorem Price.subadd (h : Price f) (s t : ℕ) : f (s+t) ≤ f s + f t := by
  obtain ⟨X,i,G,u⟩ := h
  rw [← u,← u,← u]
  exact (foldPrice.series G).add ..

end FracDenom.Swing
