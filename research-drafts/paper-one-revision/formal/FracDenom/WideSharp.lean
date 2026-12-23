/-
A logarithmic cost with a fixed real interval and a fixed
set of tight folds. Only the first exception to divisibility
by three has to be specified for the lower bound.
-/
import FracDenom.WideLate

open SimpleGraph
namespace FracDenom.Wide
open PairTable Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {m L z t r N : ℕ}

def FirstException (G : SimpleGraph V) (a b : V) (L : ℕ) :=
  (∃ z, entry G a b L z ∧ ¬ 3 ∣ z) ∧ ∀ m < L, ∀ z, entry G a b m z → 3 ∣ z

theorem small (p : fracChromaticNumber G = 8/3) (w : TreewidthLE G t)
    (g : FirstException G a b L) : 3*L ≤ 2^((5*2^(t+1)+1)*Fintype.card V) := by
  obtain ⟨⟨z,h,d⟩,f⟩ := g
  apply PairTable.lower (m := L) (z := z) (a := a) (b := b) p w
  refine ⟨?_,h,fun i j x y s u v b => ?_⟩
  · have := h.cap
    omega
  by_contra! n
  apply d
  rw [u]
  exact dvd_add (f i (by omega) x v) (f j (by omega) y b)

theorem free (h : Shows G a b (rows (late L))) :
    {z | Mass G a b (8/3) z} = Set.Icc (0:ℝ) 1 := by
  apply Set.Subset.antisymm
  · rw [h.mass]
    apply convexHull_min _ (convex_Icc _ _)
    rintro z ⟨m,z,p,l,_,rfl⟩
    exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast l)⟩
  have base (z : ℕ) (e : z ≤ 3*1) (d : 3 ∣ z) : Mass G a b (8/3) (z/3) := by
    have f := (PairTable.Named.iff h.names).mpr ⟨e,third e d L⟩
    simpa only [Nat.cast_one,mul_one] using f.mass (by decide)
  have x := base 0 (by decide) (by decide)
  have y := base 3 (by decide) (by decide)
  norm_num at x y
  exact fun _ h => x.between y h.1 h.2

theorem all_folds (h : Shows G a b (rows (late L))) (s : ℕ) :
    TightFold G s ↔ 3 ∣ s := by
  rw [h.orders]
  constructor
  · rintro ⟨m,rfl,_⟩
    exact dvd_mul_right ..
  rintro ⟨m,rfl⟩
  exact ⟨m,rfl,0,by omega,third (by omega) (dvd_zero _) L⟩

omit [DecidableEq V] [Fintype V] in
theorem exception (h : monoid G a b = late L) (e : L = 3*r+1) :
    FirstException G a b L := by
  have u (m z : ℕ) : entry G a b m z ↔ (m,z) ∈ late L := by rw [← h]; rfl
  refine ⟨⟨L,(u L L).mpr ((first (by omega) le_rfl (by omega)).mpr (.inr ⟨rfl,rfl⟩)),
    by omega⟩,fun m l z g => ?_⟩
  exact ((first (by omega) l.le g.cap).mp ((u m z).mp g)).resolve_right (fun f => l.ne f.1)

theorem sharp (e : L = 3*r+1) (hn : 63+175*(12866+804*Nat.clog 2 L) ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (a b : Fin N), Shows G a b (rows (late L)) ∧
      FirstException G a b L ∧ (∀ s, TightFold G s ↔ 3 ∣ s) ∧
      {z | Mass G a b (8/3) z} = Set.Icc (0:ℝ) 1 := by
  obtain ⟨G,a,b,h,i,_⟩ := graph (late_ne L) (late_valid L) (T := coins L) rfl (N := N)
    (by rw [late_work]; omega)
  exact ⟨G,a,b,h,exception i e,all_folds h,free h⟩

end FracDenom.Wide
