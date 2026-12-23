/-
An attached path preserves a tight table and all the realizations
with one spare, at any prescribed larger order.
-/
import FracDenom.GuardPrice
import FracDenom.BranchTail

open SimpleGraph Finset
namespace FracDenom.Guard
open Branch Series Girth ColoringTransport

variable {V : Type} {s n m d g z Q : ℕ} {G : SimpleGraph V} {x y : V} {F : Table}

theorem tail_pair (m : ℕ) (hn : 2*s ≤ n) (h : pairCount G x y s n z) :
    pairCount (tail G x m) (old V m x) (old V m y) s n z := by
  obtain ⟨Ω,i,j,f,hc,hf⟩ := h
  obtain ⟨u,hu⟩ := add_lists x m (hn.trans_eq hc.symm) f
  refine ⟨Ω,i,j,u,hc,fun _ => ?_⟩
  simp only [Fold.joint,Direct.single,hu]
  exact hf ()

theorem Runs.more [Fintype V] [DecidableEq V] (h : Runs G x y F Q d g) (m : ℕ) :
    Runs (tail G x m) (old V m x) (old V m y) F Q (d+2) g := by
  refine ⟨(old V m).injective.ne h.distinct,fun e => h.missing (left_adj e),
    Series.connected _ _ _ _ h.connected (connected_pathGraph_add_one _),?_,
    attach_wide h.wide (path_wide ..) _ _,?_,?_,?_⟩
  · exact DegLE.mono (add_le ..) (Series.degree (DegLE.of_le (by omega) h.degree)
      (DegLE.of_le (by omega) (path_degree _)) (Nat.add_le_add (h.degree x) (path_degree _ _)))
  · apply le_fracChromaticNumber
    intro f
    let r := Series.one G (pathGraph (m+1)) x 0
    exact h.lower.trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
      (pullFrac_weight _ _ _))
  · intro s z
    rw [← h.tight]
    exact ⟨Occurs.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e)) x (Direct.single y),
      tail_pair m (by omega)⟩
  · exact fun s hs hu z hz => tail_pair m (by omega) (h.spare s hs hu z hz)

end FracDenom.Guard
