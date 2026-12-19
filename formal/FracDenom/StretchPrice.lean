/-
The transformed price is the maximum ratio of the number of
symbols to the number of spare symbols. Zero folds are harmless.
-/
import FracDenom.StretchCycle

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V M : Type} [Fintype M] [DecidableEq M]
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {a : M → V} {z : Record M} {t l d : ℕ}

noncomputable def rho (G : SimpleGraph V) [Fintype G.edgeSet] (t : ℕ) :=
  fracChromaticNumber (graph G t) / (fracChromaticNumber (graph G t) - 2)

theorem optimum (hl : Two.Loop G l) (ht : Odd t) (a : M → V) :
    2 < fracChromaticNumber (graph G t) ∧
    ∃ (d : ℕ) (z : Record M), 0 < d ∧ RecordAt G a t d z ∧
      (Across.size z:ℝ) = rho G t*d := by
  classical
  obtain ⟨k,hk,⟨n,hf,hc⟩,_⟩ := small_tight_fold (graph G t)
  have hh : 2*k ≤ n := by
    obtain ⟨x,p,hp⟩ := hl
    let e : G.edgeSet := ⟨s(p.getVert 0,p.getVert (0+1)),p.adj_getVert_succ (i := 0) (by omega)⟩
    exact Two.edge_lower (linked e ht.pos) hf
  obtain ⟨Ω,i,hΩ,⟨F⟩⟩ := hf
  let z := (k,Tables.observe (Sum.inl ∘ a) F.mult)
  have hs : Across.size z = n := (observed_count _ _ _).trans ((count_mult F).trans hΩ)
  have hz : RecordAt G a t (n-2*k) z :=
    ⟨Across.assign F,by rw [hs]; change n = 2*k+_; omega⟩
  have hp : 2*k < n := by
    obtain ⟨w,_,hw,hw'⟩ := (hz.read ht).count
    have hh := hw.limit hl
    rw [hs] at hw'
    by_contra! hu
    rw [Nat.sub_eq_zero_of_le hu,mul_zero,mul_zero] at hh
    omega
  have hχ : 2 < fracChromaticNumber (graph G t) := by
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg k)
    rw [← hc]
    exact_mod_cast hp
  refine ⟨hχ,n-2*k,z,by omega,hz,?_⟩
  rw [hs,rho,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_mul_div,
    eq_div_iff (sub_pos.mpr hχ).ne',hc]
  ring

theorem above (hl : Two.Loop G l) (ht : Odd t) :
    2 < fracChromaticNumber (graph G t) :=
  (optimum hl ht (Empty.elim : Empty → V)).1

theorem RecordAt.limit (hl : Two.Loop G l) (ht : Odd t) (hz : RecordAt G a t d z) :
    (Across.size z:ℝ) ≤ rho G t*d := by
  have hh := sub_pos.mpr (above hl ht)
  have he : (Across.size z : ℝ) = 2*z.1+d := by exact_mod_cast hz.2
  have hc := Excess.lower hz.1
  change fracChromaticNumber (graph G t) * z.1 ≤ (Across.size z:ℝ) at hc
  rw [rho,div_mul_eq_mul_div,le_div_iff₀ hh]
  linarith [congrArg (fun x : ℝ => fracChromaticNumber (graph G t)*x) he]

theorem recover (hl : Two.Loop G l) (ht : Odd t) :
    fracChromaticNumber (graph G t) = 2+2/(rho G t-1) := by
  have h := sub_pos.mpr (above hl ht)
  rw [rho,div_sub_one h.ne',show fracChromaticNumber (graph G t) -
    (fracChromaticNumber (graph G t)-2) = 2 by ring,div_div_eq_mul_div]
  ring

theorem rate_pos (hl : Two.Loop G l) (ht : Odd t) : 1 < rho G t := by
  exact (one_lt_div (sub_pos.mpr (above hl ht))).mpr (by linarith)

end FracDenom.Stretch
