/-
The arithmetic of the first tight fold and the period. The gcd
can be read from any two consecutive sufficiently large multiples.
-/
import FracDenom.GapData

open SimpleGraph
namespace FracDenom.Rounded

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {D : Band} {L : List Band} {N g u v a b m s t : ℕ}

theorem Band.times (h : D.fits m) (s : ℕ) : D.fits (m*s) := by
  obtain ⟨z,f,g⟩ := h
  refine ⟨z*s,?_⟩
  unfold atScale
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  exact ⟨Nat.mul_le_mul_right s f,Nat.mul_le_mul_right s g⟩

theorem Band.large (h : D.x < D.y) (e : D.q ≤ m) : D.fits m := by
  have f := height_range D.pos D.x m
  have g := Nat.mul_le_mul_right m h
  rw [Nat.succ_mul] at g
  exact ⟨_,f.1,by omega⟩

theorem Band.diff (h : D.x = D.y) (g : D.fits m) (f : D.fits (m+s)) : D.fits s := by
  obtain ⟨a,l,r⟩ := g
  obtain ⟨b,u,v⟩ := f
  rw [← h] at r v
  rw [mul_add] at u v
  refine ⟨b-a,?_⟩
  unfold atScale
  rw [Nat.mul_sub,← h]
  omega

theorem Generated.le (h : Generated u v s) (hs : 0 < s) (e : u ≤ v) : u ≤ s := by
  obtain ⟨A,C,rfl⟩ := h
  by_cases a : 0 < A
  · exact (Nat.le_mul_of_pos_right u a).trans (Nat.le_add_right _ _)
  have t : 0 < C := by
    by_contra! e
    simp [show A = 0 by omega,show C = 0 by omega] at hs
  exact e.trans ((Nat.le_mul_of_pos_right v t).trans (Nat.le_add_left _ _))

theorem Generated.left (u v : ℕ) : Generated u v u := ⟨1,0,by simp⟩

theorem Generated.right (u v : ℕ) : Generated u v v := ⟨0,1,by simp⟩

theorem Scale.le (h : Scale g u v s) (hs : 0 < s) (e : u ≤ v) : g*u ≤ s := by
  obtain ⟨k,rfl,h⟩ := h
  exact Nat.mul_le_mul_left _ (h.le (Nat.pos_of_mul_pos_left hs) e)

theorem Window.first (w : Window G i j D L) (hg : 0 < g) (hu : 0 < u) (e : u ≤ v)
    (h : ∀ m, Fits L m ↔ Scale g u v m) (f : D.fits (g*u)) : FirstFold G (3*(g*u)) := by
  have l := (w.normalized _).mpr ⟨f,(h _).mpr ⟨u,rfl,Generated.left _ _⟩⟩
  refine ⟨by positivity,l,?_⟩
  intro s hs t
  obtain ⟨m,rfl,g⟩ := (w.orders _).mp t
  have a := ((h _).mp (fits_cons.mp g).2).le (by omega) e
  omega

theorem Window.base_dvd (w : Window G i j D L)
    (h : ∀ m, Fits L m ↔ Scale g u v m) : 3*g ∣ tightGcd G := by
  apply Nat.dvd_setGcd_iff.mpr
  intro s hs
  obtain ⟨m,rfl,f⟩ := (w.orders _).mp hs
  obtain ⟨k,rfl,_⟩ := (h m).mp (fits_cons.mp f).2
  exact ⟨k,(mul_assoc _ _ _).symm⟩

theorem Window.gcd (w : Window G i j D L) (hg : 0 < g) (hu : 0 < u)
    (h : ∀ m, Fits L m ↔ Scale g u (u+1) m)
    (f : D.x < D.y ∨ D.fits g) : tightGcd G = 3*g := by
  have ready (k : ℕ) (e : D.q ≤ k) (s : Generated u (u+1) k) :
      TightFold G (3*g*k) := by
    rw [mul_assoc,w.normalized,h]
    refine ⟨?_,k,rfl,s⟩
    rcases f with t|t
    · exact Band.large t (e.trans (Nat.le_mul_of_pos_left k hg))
    exact Band.times t k
  have l := Nat.le_mul_of_pos_left D.q hu
  have a := (ready (u*D.q) l ⟨D.q,0,by simp⟩).gcd
  have b := (ready (u*D.q+1) (by omega) ⟨D.q-1,1,by
    have := D.pos
    rw [mul_one,← add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel this]⟩).gcd
  rw [Nat.mul_succ] at b
  exact Nat.dvd_antisymm ((Nat.dvd_add_right a).mp b) (w.base_dvd h)

end FracDenom.Rounded
