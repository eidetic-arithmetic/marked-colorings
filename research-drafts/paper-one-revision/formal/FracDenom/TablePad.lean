/-
Arbitrary order above an exponential size threshold, with
no change to the named assignments or inter-site distances.
-/
import FracDenom.TableCombine

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Girth Branch
variable {V I : Type} {G : SimpleGraph V} {a : I → V} {s n g d : ℕ}
    {f : ℕ → ℕ} {E : Finset ℕ} {R : Record f I}

theorem Frame.more [Fintype V] (h : Frame G a g d) (x : V) (m : ℕ) :
    Frame (tail G x m) (old V m ∘ a) g (d+2) := by
  classical
  refine ⟨Series.connected _ _ _ _ h.connected (connected_pathGraph_add_one _),
    Series.degree (DegLE.of_le (by omega) h.degree) (DegLE.of_le (by omega) (path_degree _))
      (Nat.add_le_add (h.degree x) (path_degree _ _)),
    wedge x 0 h.girth (path_wide ..),?_⟩
  let r : Long V m → V := Sum.elim id (fun _ => x)
  have hs : Side G (tail G x m) (old V m) r := by
    refine Girth.side (fun _ => rfl) x ?_
    intro w
    by_cases he : w = 0 <;> simp [Series.right,r,he]
  intro i j hij w
  obtain ⟨q,_,hq,_⟩ := hs.collapse w.bypass_isPath.isTrail
  exact (h.far i j hij q).trans (hq.trans w.length_bypass_le_length)

theorem same (x : V) (m : ℕ) (hn : 2*s ≤ n) (X : I → Palette n s) :
    Supports (tail G x m) (old V m ∘ a) X ↔ Supports G a X := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e)),hu⟩
  rintro ⟨u,hu⟩
  obtain ⟨v,hv⟩ := add_lists x m (by simpa using hn) u
  exact ⟨v,fun i => (hv _).trans (hu i)⟩

theorem Report.more (h : Report G a f E R) (hb : Basis f) (x : V) (m : ℕ) :
    Report (tail G x m) (old V m ∘ a) f E R := by
  constructor
  · rintro s n ⟨Ω,i,he,⟨u⟩⟩
    exact h.floor ⟨Ω,i,he,⟨u.pull (old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e))⟩⟩
  · intro s X
    rw [same x m (by have := hb.room s; omega),h.budget]
  intro s n hn X
  exact (same x m (by have := hb.room s; omega) X).mpr (h.extra hn X)

theorem Provides.every (h : Provides f E R) (hb : Basis f) :
    ∃ d A B : ℕ, 0 < A ∧ 2 ≤ B ∧ ∀ g N : ℕ, A*B^g ≤ N →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (a : I → V),
        Fintype.card V = N ∧ Frame G a g d ∧ Report G a f E R := by
  classical
  obtain ⟨d,A,B,h⟩ := h
  refine ⟨d+2,A+1,B+2,by omega,by omega,fun g N hN => ?_⟩
  obtain ⟨V,i,G,a,p,hV,e⟩ := h g
  obtain ⟨x⟩ := p.connected.nonempty
  have hl : Fintype.card V ≤ N := hV.trans (le_trans (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_left (by omega : B ≤ B+2) g)) hN)
  let m := N - Fintype.card V
  exact ⟨Long V m,inferInstance,_,_,(add_order m).trans (Nat.add_sub_of_le hl),
    p.more x m,e.more hb x m⟩

end FracDenom.Interpolation
