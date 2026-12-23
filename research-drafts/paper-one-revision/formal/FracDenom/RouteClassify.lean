/-
At price 8/3 the additive law and an integer point in the
visible interval at each prescribed fold are the only restrictions.
-/
import FracDenom.RouteMonoid
import FracDenom.GapNecessary

open SimpleGraph
namespace FracDenom.Exchange
open Quota Rounded Balance Excess Halves

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {D : Band} {S : AddSubmonoid ℕ} {T : Finset ℕ} {m N : ℕ}

def grades (G : SimpleGraph V) : AddSubmonoid ℕ where
  carrier := {m | TightFold G (3*m)}
  zero_mem' := by rw [Set.mem_ofPred_eq,mul_zero]; exact (tightScales G).zero_mem
  add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,mul_add]
    exact TightFold.add ha hb

def Compatible (D : Band) (S : AddSubmonoid ℕ) := S ≠ ⊥ ∧ ∀ m ∈ S, D.fits m

theorem grade_ne (h : fracChromaticNumber G = 8/3) : grades G ≠ ⊥ := by
  obtain ⟨s,p,f,_⟩ := small_tight_fold G
  obtain ⟨m,rfl⟩ := Petal.divides h f
  intro t
  have r : m ∈ grades G := f
  rw [t,AddSubmonoid.mem_bot] at r
  omega

theorem necessary (h : Shows G i j D) : Compatible D (grades G) := by
  refine ⟨grade_ne h.1,fun m e => ?_⟩
  by_cases u : m = 0
  · subst m
    exact ⟨0,by simp [Band.atScale]⟩
  exact h.fits (by omega) e

def GraphData (D : Band) (S : AddSubmonoid ℕ) (N : ℕ) :=
  ∃ (G : SimpleGraph (Fin N)) (i j : Fin N),
    Display G i j D (fun m => m ∈ S) ∧ grades G = S

theorem extract (w : Display G i j D (fun m => m ∈ S)) (s : ℕ) :
    TightFold G s ↔ ∃ m ∈ S, s = 3*m ∧ D.fits m := by
  rw [w.orders]
  exact exists_congr fun _ => by tauto

theorem exact_grades (w : Display G i j D (fun m => m ∈ S)) (h : Compatible D S) :
    grades G = S := by
  ext m
  change TightFold G (3*m) ↔ m ∈ S
  rw [extract w]
  constructor
  · rintro ⟨a,f,e,_⟩
    rwa [show m = a by omega]
  intro f
  exact ⟨m,f,rfl,h.2 m f⟩

def order (D : Band) (T : Finset ℕ) := 63+175*(66+180*D.bits+budget T)

theorem prescribe (h : Compatible D S) (e : AddSubmonoid.closure (T : Set ℕ) = S)
    (hn : order D T ≤ N) : GraphData D S N := by
  have g := gate T
  rw [e] at g
  obtain ⟨G,i,j,w⟩ := install D g (live _ h.1) (N := N) (by unfold order at hn; omega)
  exact ⟨G,i,j,w,exact_grades w h⟩

theorem classify (D : Band) (S : AddSubmonoid ℕ) :
    Compatible D S ↔ ∃ N₀, ∀ N ≥ N₀, GraphData D S N := by
  constructor
  · intro h
    obtain ⟨T,e,f⟩ := (AddSubmonoid.fg_iff S).mp (Nat.addSubmonoid_fg S)
    have g : AddSubmonoid.closure (f.toFinset : Set ℕ) = S := by simpa using e
    exact ⟨order D f.toFinset,fun _ hn => prescribe h g hn⟩
  rintro ⟨N,h⟩
  obtain ⟨G,i,j,w,rfl⟩ := h N le_rfl
  exact necessary (G := G) (i := i) (j := j) ⟨w.price,w.mass⟩

theorem universal (S : AddSubmonoid ℕ) (h : S ≠ ⊥) :
    ∃ N₀, ∀ N ≥ N₀, GraphData Rounded.free S N :=
  (classify _ _).mp ⟨h,fun m _ => free_fits m⟩

theorem all_lists (w : Display G i j Rounded.free (fun m => m ∈ S))
    {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (hn : Fintype.card Ω = 8*m) (X Y : State Ω (3*m)) :
    (∃ F : Fold G Ω (3*m), F.colors i = X.val ∧ F.colors j = Y.val) ↔ m ∈ S := by
  have g : Rounded.free.atScale m (meet X Y) := by simpa [Band.atScale,Rounded.free] using meet_le X Y
  rw [w.exact hn rfl,and_iff_right g]

end FracDenom.Exchange
