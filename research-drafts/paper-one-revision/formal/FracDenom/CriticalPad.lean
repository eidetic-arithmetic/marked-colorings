/-
The price and all two-terminal prescriptions survive padding
by a path. This also preserves the girth after insertion.
-/
import FracDenom.CriticalPrice
import FracDenom.BranchTail

open SimpleGraph Finset
namespace FracDenom.Critical
open Branch Series Girth

variable {V : Type} {G : SimpleGraph V} {x y : V} {s g D n z : ℕ}
    {E : Finset ℕ} {f : ℕ → ℕ}

theorem Place.pad [Fintype V] (h : Place G x y g D) (m : ℕ) :
    Place (tail G x m) (old V m x) (old V m y) g (D+2) := by
  classical
  exact ⟨Series.connected _ _ _ _ h.connected (connected_pathGraph_add_one _),
    (old V m).injective.ne h.distinct,fun e => h.missing (left_adj e),
    Series.degree (DegLE.of_le (by omega) h.degree) (DegLE.of_le (by omega) (path_degree _))
      (Nat.add_le_add (h.degree x) (path_degree _ _)),
    attach_wide h.girth (path_wide ..) x 0⟩

theorem original (m : ℕ)
    (h : pairCount (tail G x m) (old V m x) (old V m y) s n z) :
    pairCount G x y s n z :=
  Occurs.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e))
    x (Direct.single y) h

theorem longer (m : ℕ) (hn : 2*s ≤ n) (h : pairCount G x y s n z) :
    pairCount (tail G x m) (old V m x) (old V m y) s n z := by
  obtain ⟨Ω,i,j,u,he,hu⟩ := h
  obtain ⟨w,hw⟩ := add_lists x m (hn.trans_eq he.symm) u
  refine ⟨Ω,i,j,w,he,fun _ => ?_⟩
  change w.joint _ (old V m y) = z
  rw [Fold.joint,hw,hw]
  exact hu ()

theorem Tests.pad (h : Tests G x y f f E) (hn : ∀ s, 2*s ≤ f s) (m : ℕ) :
    Tests (tail G x m) (old V m x) (old V m y) f f E := by
  refine ⟨fun _ _ _ hh => h.floor _ _ _ (original m hh),?_,
    fun s hs z hz => longer m (hn s) (h.free s hs z hz),
    fun s hs hr => h.fails s hs (original m hr),
    fun s => longer m ((hn s).trans (Nat.le_succ _)) (h.extra s)⟩
  intro s
  obtain ⟨z,hz⟩ := h.fits s
  exact ⟨z,longer m (hn s) hz⟩

theorem Builds.every (h : Builds f f E) (hn : ∀ s, 2*s ≤ f s) :
    ∃ D A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V),
        Fintype.card V = N ∧ Place G x y g D ∧ Tests G x y f f E := by
  classical
  obtain ⟨D,A,B,h⟩ := h
  refine ⟨D+2,A+1,B+2,by omega,by omega,fun g N hN => ?_⟩
  obtain ⟨V,i,G,x,y,p,hV,e⟩ := h g
  have hl : Fintype.card V ≤ N := hV.trans (le_trans (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_left (by omega : B ≤ B+2) g)) hN)
  let m := N - Fintype.card V
  exact ⟨Long V m,inferInstance,_,_,_,(add_order m).trans (Nat.add_sub_of_le hl),
    p.pad m,e.pad hn m⟩

end FracDenom.Critical
