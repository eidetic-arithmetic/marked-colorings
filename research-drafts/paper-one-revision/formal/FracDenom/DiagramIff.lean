/-
The intrinsic characterization. With no size bound the matching,
drawing, and simultaneous prices impose no further restrictions on
the diagram of exact counts.
-/
import FracDenom.DiagramExact
import FracDenom.DiagramPlanar

open SimpleGraph
namespace FracDenom.Diagram

variable {V J : Type} [Fintype V] [DecidableEq V] {m L : ℕ} {M : Family J m}
    {H : Finset J → SimpleGraph V} {a : V} {b : Fin m → V}

theorem necessary (hh : Monotone H)
    (he : ∀ T s z, Occurs (H T) a b s (3*s) z ↔ (s,z) ∈ M T) : Regular M := by
  refine ⟨?_,?_,?_⟩
  · intro T U h
    rintro ⟨s,z⟩ hp
    obtain ⟨Ω,i,j,f,hf,hz⟩ := (he U s z).mpr hp
    exact (he T s z).mp ⟨Ω,i,j,f.pull id (fun _ _ e => hh h e),hf,hz⟩
  · rintro T ⟨s,z⟩ hp i
    obtain ⟨Ω,k,j,f,hf,hz⟩ := (he T s z).mpr hp
    exact (hz i).symm.trans_le (f.joint_le _ _)
  · intro T
    have h : M T = named (H T) a b := by
      ext p
      exact (he _ p.1 p.2).symm.trans (named_iff _ _ _ _).symm
    rw [h]
    exact named_fg _ _ _

def Observable (M : Family J m) :=
  ∃ (V : Type) (_ : Fintype V) (H : Finset J → SimpleGraph V) (a : V) (b : Fin m → V),
    Monotone H ∧ ∀ T s z, Occurs (H T) a b s (3*s) z ↔ (s,z) ∈ M T

theorem Observable.regular (e : Observable M) : Regular M := by
  classical
  obtain ⟨V,i,H,x,y,hh,he⟩ := e
  exact necessary hh he

variable [Fintype J]

theorem Attainable.observable (e : Attainable M L) : Observable M := by
  obtain ⟨V,i,j,G,w,x,y,_,h⟩ := e
  exact ⟨V,i,select G w,x,y,select_mono G w,fun T => (h.setting T).exact⟩

theorem characterize (hl : 0 < L) :
    (Observable M ↔ Regular M) ∧ (Regular M ↔ Attainable M L) :=
  ⟨⟨Observable.regular,fun h => (h.realize hl).observable⟩,
    ⟨fun h => h.realize hl,fun h => h.observable.regular⟩⟩

theorem simulate (hl : 0 < L) (hh : Monotone H) (a : V) (b : Fin m → V) :
    Attainable (fun T => named (H T) a b) L :=
  (necessary hh (a := a) (b := b) (fun T s z => (named_iff (H T) a b (s,z)).symm)).realize hl

end FracDenom.Diagram
