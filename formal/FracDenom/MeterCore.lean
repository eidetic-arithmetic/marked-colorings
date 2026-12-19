/-
An interface that passes through an array even if some of the
input labels are unused.
-/
import FracDenom.MeterSlack
import FracDenom.MeterSound
import FracDenom.BoardPolytope

set_option synthInstance.maxSize 10000
set_option maxHeartbeats 800000
open SimpleGraph Finset

namespace FracDenom.Meter
open Reg Direct SectorProg Sectors

variable {h u v : ℕ}

structure Response {A : Type} [Fintype A] [DecidableEq A]
    (h u v : ℕ) (G : SimpleGraph A) (a b : A) : Prop where
  lower : 3 ≤ fracChromaticNumber G
  read : ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {b} = (u:ℝ)/v
  exact : ∀ t, pairCount G a b (v*t) (3*(v*t)) (u*t)
  spare : ∀ {s z d : ℕ}, z ≤ s → 1 ≤ d →
    |(z:ℝ) - u*((s:ℝ)/v)| ≤ 2^h * (d:ℝ) → pairCount G a b s (3*s+d) z

theorem compile (hu : u ≤ v) (hv : 0 < v) (hl : v < 2^h) :
    Response h u v (core h u v) (ref h u v) (out h u v) := by
  let P := prog h u v
  let S := sys P
  refine ⟨(core_triangles S alpha).chi,?_,?_,fun hz hd he => spare hu hv hl hz hd he⟩
  · intro f hf
    obtain ⟨Ω,_,p,σ,hm,hx⟩ := (Direct.transfer_real S
      (fun w => eventMass f.w markA (markB w))).mp ⟨f,hf,fun _ => rfl⟩
    simpa only [hx,markA,markB,TableSystem.mark,image_singleton,ref,out,
      alpha,beta,mul_one_div] using Meter.sound hu hv hl (SectorProg.sound P hm)
  · intro t
    obtain ⟨f,hf,hx⟩ := integral hu hv hl t
    obtain ⟨hok,heq,hcount⟩ := SectorProg.complete P hf
    obtain ⟨l,hl⟩ := Direct.transfer_int S _ hok heq
    refine Occurs.ofInt (core_triangles S alpha) (fun _ => core_triangles S _) l (fun _ => ?_)
    simpa [markA,markB,TableSystem.mark,ref,out,alpha,beta,single] using
      (hl (wv (0,Z))).trans ((hcount _).trans hx)

end FracDenom.Meter
