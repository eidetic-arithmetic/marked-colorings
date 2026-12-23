/-
Any two generators can be imposed independently of a visible
interval, by adding one point and one interval to the list.
-/
import FracDenom.GapPair

open SimpleGraph
namespace FracDenom.Rounded
open Excess Halves Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {D : Band} {L : List Band} {N g u v a b m s t : ℕ}

def Scale (g u v m : ℕ) := ∃ k, m = g*k ∧ Generated u v k

theorem Neighbors.tests (h : Neighbors u v a b) (hg : 0 < g) :
    Fits [block hg,h.band hg] m ↔ Scale g u v m := by
  rw [fits_cons,fits_cons,block_iff]
  constructor
  · rintro ⟨⟨k,rfl⟩,e,_⟩
    exact ⟨k,rfl,(h.fits hg).mp e⟩
  rintro ⟨k,rfl,f⟩
  exact ⟨dvd_mul_right _ _,(h.fits hg).mpr f,by simp [Fits]⟩

theorem Neighbors.small (h : Neighbors u v a b) (hg : 0 < g) (ht : g*(u*v) ≤ 2^t) :
    cost (D :: [block hg,h.band hg]) ≤ 32263+31500*D.bits+63000*t := by
  have le : g ≤ g*(u*v) := Nat.le_mul_of_pos_right g (Nat.mul_pos h.left h.right)
  have l : (block hg).bits ≤ t :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le.trans ht)
  have r : (h.band hg).bits ≤ t :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ht
  simp only [cost,budget]
  omega

theorem pair (D : Band) (hg : 0 < g) (hu : 0 < u) (hv : 0 < v) (h : u.Coprime v)
    (ht : g*(u*v) ≤ 2^t) (hn : 32263+31500*D.bits+63000*t ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (i j : Fin N) (L : List Band),
      Window G i j D L ∧ ∀ m, Fits L m ↔ Scale g u v m := by
  obtain ⟨a,b,e⟩ := neighbors hu hv h
  obtain ⟨G,i,j,w⟩ := Rounded.realize D _ ((e.small hg ht).trans hn)
  exact ⟨G,i,j,_,w,fun _ => e.tests hg⟩

theorem Window.normalized (w : Window G i j D L) (m : ℕ) :
    TightFold G (3*m) ↔ D.fits m ∧ Fits L m := by
  rw [w.orders]
  constructor
  · rintro ⟨k,e,h⟩
    rw [show m = k by omega]
    exact fits_cons.mp h
  exact fun h => ⟨m,rfl,fits_cons.mpr h⟩

theorem Window.all_lists (w : Window G i j free L) {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (hn : Fintype.card Ω = 8*m) (X Y : State Ω (3*m)) :
    (∃ F : Fold G Ω (3*m), F.colors i = X.val ∧ F.colors j = Y.val) ↔ TightFold G (3*m) := by
  have g : free.atScale m (meet X Y) := by simpa [Band.atScale,free] using meet_le X Y
  rw [w.exact hn rfl,w.normalized,and_iff_right g,and_iff_right (free_fits m)]

theorem Window.all_masses (w : Window G i j free L) (z : ℝ) :
    Mass G i j (8/3) z ↔ 0 ≤ z ∧ z ≤ 1 := by
  rw [w.mass]
  norm_num [free]

end FracDenom.Rounded
