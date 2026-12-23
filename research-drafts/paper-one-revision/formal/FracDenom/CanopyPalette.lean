/-
Every switch setting has the same representatives. At the boundary
they retain the entire assignment on the original vertex set.
-/
import FracDenom.CanopyBuild
import FracDenom.DistantLaw

open SimpleGraph Finset
namespace FracDenom.Canopy
open Girth ColoringTransport

variable {V Ω : Type} {p k b g s n : ℕ} {S : Finset V} {R F : SimpleGraph V}
    {B : V → Slot V} {J : Blocks B}

def includeBlock (J : Blocks B) (F : SimpleGraph V) (v : V) : J v →g net B J F :=
  ⟨attach B v,fun e => inner F v e⟩

namespace Machine
variable [Fintype V] (h : Machine R S p k b g B J)
include h

theorem same_block (F : SimpleGraph V) (v : V) (x y : (B v).X) :
    (net B J F).Reachable (attach B v x) (attach B v y) :=
  Reachable.map (includeBlock J F v) ((h.good v).connected x y)

theorem along {v w : V} (e : F.Reachable v w) :
    (net B J F).Reachable (home B v) (home B w) := by
  obtain ⟨path⟩ := e
  induction path with
  | nil => exact Reachable.refl _
  | cons e _ ih =>
    exact (h.same_block F _ _ _).trans (((read_edge J _ _ _).mpr e).reachable.trans
      ((h.same_block F _ _ _).trans ih))

theorem connected (hf : F.Connected) : (net B J F).Connected := by
  obtain ⟨x⟩ := hf.nonempty
  refine @Connected.mk _ _ ?_ ⟨home B x⟩
  intro a b
  exact (h.same_block F _ _ _).trans ((h.along (hf a.1 b.1)).trans (h.same_block F _ _ _))

theorem extend [Fintype Ω] [DecidableEq Ω] (F : SimpleGraph V) (he : p*s ≤ k*Fintype.card Ω) :
    LiftAt F id (net B J F) (home B) Ω s := by
  intro f
  choose u hu using fun i => (h.good i).fill he (f.colors i) (f.size i)
  refine ⟨⟨fun x => (u x.1).colors x.2,fun x => (u x.1).size x.2,?_⟩,
    fun i => (hu i none).symm⟩
  rintro x y (a|⟨v,e⟩)
  · rw [a.2.1,a.2.2,hu,hu]
    exact f.separate a.1
  · obtain ⟨i,j,hij,rfl,rfl⟩ := (map_adj ..).mp e
    exact (u v).separate hij

theorem port [Fintype Ω] [DecidableEq Ω] (he : p*s = k*Fintype.card Ω)
    (f : Fold (net B J F) Ω s) (v w : V) : f.colors (pin B v w) = f.colors (home B v) :=
  (h.good v).agree he (f.pull (attach B v) (fun _ _ e => inner F v e)) (some w)

theorem back [Fintype Ω] [DecidableEq Ω] (F : SimpleGraph V) (he : p*s = k*Fintype.card Ω) :
    LiftAt (net B J F) (home B) F id Ω s := by
  intro f
  refine ⟨⟨fun v => f.colors (home B v),fun v => f.size _,?_⟩,fun _ => rfl⟩
  intro v w e
  rw [← h.port he f v w,← h.port he f w v]
  exact f.separate ((read_edge ..).mpr e)

theorem forward (he : p*s ≤ k*n) (hf : HasFold F s n) : HasFold (net B J F) s n := by
  classical
  obtain ⟨Ω,i,hm,⟨f⟩⟩ := hf
  obtain ⟨u,_⟩ := h.extend F (by rw [hm]; exact he) f
  exact ⟨Ω,i,hm,⟨u⟩⟩

theorem boundary (F : SimpleGraph V) (he : p*s = k*n) :
    HasFold (net B J F) s n ↔ HasFold F s n := by
  classical
  refine ⟨?_,h.forward he.le⟩
  rintro ⟨Ω,i,hm,⟨f⟩⟩
  obtain ⟨u,_⟩ := h.back F (by rw [hm]; exact he) f
  exact ⟨Ω,i,hm,⟨u⟩⟩

variable [DecidableEq V]

theorem tight (f : FracColoring (net B J F)) (hf : f.weight = (p:ℝ)/k)
    (x : Hub B) (hx : x.1 ∈ S) : f.TightAt x :=
  tight_map ((h.good x.1).tight hx) (includeBlock J F x.1) f hf x.2

theorem lower (F : SimpleGraph V) (hs : S.Nonempty) : (p:ℝ)/k ≤ fracChromaticNumber (net B J F) := by
  obtain ⟨v,hv⟩ := hs
  apply le_fracChromaticNumber
  intro f
  let r := includeBlock J F v
  exact ((h.good v).lower hv).trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
    (pullFrac_weight _ _ _))

theorem at_base (F : SimpleGraph V) (hs : S.Nonempty) (hk : 0 < k) :
    fracChromaticNumber (net B J F) = (p:ℝ)/k ↔ fracChromaticNumber F ≤ (p:ℝ)/k := by
  constructor
  · intro he
    obtain ⟨s,ht,⟨n,hf,hn⟩,_⟩ := small_tight_fold (net B J F)
    rw [he] at hn
    have hc : (n:ℝ) * k = p*s := by
      rw [hn]; field_simp
    rw [mul_comm] at hc
    apply (((h.boundary F (by exact_mod_cast hc.symm : p*s = k*n)).mp hf).ratio ht).trans_eq
    rw [hn,mul_div_cancel_right₀ _ (by positivity)]
  · intro he
    obtain ⟨t,ht,⟨n,hf,hn⟩,_⟩ := small_tight_fold F
    have hq : (n:ℝ) ≤ (p:ℝ)/k*t := hn.trans_le (by gcongr)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (n:ℝ)] at hq
    have hh : HasFold F (k*t) (p*t) := (hf.mul k).pad (by exact_mod_cast hq)
    apply le_antisymm _ (h.lower F hs)
    apply ((h.forward (le_of_eq (by ring)) hh).ratio (Nat.mul_pos hk ht)).trans_eq
    push_cast
    field_simp

theorem law (F : SimpleGraph V) (hk : 0 < k) (μ : ((V → Bool) → ℝ) → ℝ) :
    (∃ d : FracColoring (net B J F), d.weight = (p:ℝ)/k ∧ (∀ x, d.TightAt x) ∧
      fullLaw d (home B) = μ) ↔
    ∃ f : FracColoring F, f.weight = (p:ℝ)/k ∧ (∀ x, f.TightAt x) ∧ fullLaw f id = μ := by
  constructor
  · rintro ⟨d,hd,ht,rfl⟩
    obtain ⟨f,hf,hf',he⟩ := LiftAt.exact (p := p) hk (a := ⇑(home B)) (b := id)
      (fun _ _ _ => h.back F (by rw [Fintype.card_fin]; ring)) d hd ht
    exact ⟨f,hf,hf',he.symm⟩
  · rintro ⟨f,hf,ht,rfl⟩
    obtain ⟨d,hd,hd',he⟩ := LiftAt.exact (p := p) hk (a := id) (b := ⇑(home B))
      (fun _ _ _ => h.extend F (by rw [Fintype.card_fin]; exact le_of_eq (by ring))) f hf ht
    exact ⟨d,hd,hd',he.symm⟩

end Machine
end FracDenom.Canopy
