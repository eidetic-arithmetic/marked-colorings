/-
Exact representations of polytopes at `χ_f = 3`.

`Exact` collects what it means for one graph to represent a rational polytope over the reals and
at every integral scale.  Two facts suffice: every optimal coloring reads a point of the
polytope, and every lattice point of a dilation is read by an integral coloring (`exact_of`).
A count program with the corresponding two properties therefore gives an exact representation
of linear size in the program (`exact_of_prog`), and the binary program of Paper I gives one for
every nonempty rational polytope in the unit cube (`polytope3`).
-/
import FracDenom.SectorProg
import FracDenom.ProgramCost
import FracDenom.Polytope
import FracDenom.Binary

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Base3

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- `G` with the marks `A₀`, `B i` represents `{x : A x ≤ c}` exactly, with `χ_f(G) = 3`. -/
structure Exact (A : R → Fin m → ℤ) (c : R → ℤ) {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (A₀ : Finset W) (B : Fin m → Finset W) : Prop where
  chi : fracChromaticNumber G = 3
  disj : ∀ i, Disjoint A₀ (B i)
  int : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℤ,
    (∃ lam : IntColoring G 3 s, ∀ i, (intEvent lam.w A₀ (B i) : ℤ) = z i) ↔
      ∀ r, ∑ i, A r i * z i ≤ c r * s
  real : ∀ x : Fin m → ℝ,
    (∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w A₀ (B i) = x i) ↔ Poly.Mem A c x

section

variable {A : R → Fin m → ℤ} {c : R → ℤ} {W : Type} [Fintype W] [DecidableEq W]
  {G : SimpleGraph W} {A₀ : Finset W} {B : Fin m → Finset W}

lemma real_complete_of (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hint : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
      ∃ lam : IntColoring G 3 s, ∀ i, intEvent lam.w A₀ (B i) = z i)
    {x : Fin m → ℝ} (hx : Poly.Mem A c x) :
    ∃ f : FracColoring G, f.weight = 3 ∧ ∀ i, eventMass f.w A₀ (B i) = x i := by
  classical
  obtain ⟨ι, _, θ, y, hθ, hθ1, hy, hxy⟩ := Poly.ratComb hbox x hx
  have hpt : ∀ k, ∃ s : ℕ, ∃ hs : 1 ≤ s, ∃ lam : IntColoring G 3 s,
      ∀ i, (intEvent lam.w A₀ (B i) : ℝ) = y k i * s := by
    intro k
    obtain ⟨s, hs, z, hz, hzs, hzA⟩ := Poly.int_point A c (hy k).1 (hy k).2 (hbox _ (hy k).1)
    obtain ⟨lam, hlam⟩ := hint s hs z hzs hzA
    exact ⟨s, hs, lam, fun i => by rw [hlam i, hz i]⟩
  choose s hs lam hlam using hpt
  let F : ι → FracColoring G := fun k => IntColoring.toFrac (hs k) (lam k)
  refine ⟨⟨fun I => ∑ k, θ k * (F k).w I,
    fun I => Finset.sum_nonneg fun k _ => mul_nonneg (hθ k) ((F k).nonneg I),
    fun I hI => Finset.sum_eq_zero fun k _ => by rw [(F k).indep I hI, mul_zero],
    fun v => ?_⟩, ?_, fun i => ?_⟩
  · rw [Finset.sum_comm]
    calc (1 : ℝ) = ∑ k, θ k * 1 := by simp [hθ1]
      _ ≤ ∑ k, ∑ I ∈ univ.filter (fun I : Finset (W) => v ∈ I), θ k * (F k).w I := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((F k).cover v) (hθ k)
  · unfold FracColoring.weight
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ I, (F k).w I = 3 := fun k => by
      have := IntColoring.toFrac_weight (hs k) (lam k); exact_mod_cast this
    simp only [this, ← Finset.sum_mul, hθ1, one_mul]
  · unfold eventMass
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ I ∈ univ.filter (MeetsBoth A₀ (B i)), (F k).w I = y k i := by
      intro k
      have := IntColoring.toFrac_event (hs k) (lam k) A₀ (B i)
      unfold eventMass at this
      rw [this, hlam k i]
      have : (0 : ℝ) < s k := by exact_mod_cast hs k
      field_simp
    simp only [this]
    rw [hxy]
    simp [Finset.sum_apply, smul_eq_mul]


/-- Real soundness and integral completeness give an exact representation. -/
theorem exact_of (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hdisj : ∀ i, Disjoint A₀ (B i)) (h3 : (3 : ℝ) ≤ fracChromaticNumber G)
    (hreal : ∀ f : FracColoring G, f.weight = 3 →
      Poly.Mem A c (fun i => eventMass f.w A₀ (B i)))
    (hint : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) →
      ∃ lam : IntColoring G 3 s, ∀ i, intEvent lam.w A₀ (B i) = z i) :
    Exact A c G A₀ B := by
  classical
  have hsound : ∀ s : ℕ, 1 ≤ s → ∀ lam : IntColoring G 3 s, ∀ r,
      ∑ i, A r i * (intEvent lam.w A₀ (B i) : ℤ) ≤ c r * s := by
    intro s hs lam r
    have h := hreal (IntColoring.toFrac hs lam) (by have := IntColoring.toFrac_weight hs lam; exact_mod_cast this) r
    simp only [Poly.val, IntColoring.toFrac_event] at h
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have : ((∑ i, A r i * (intEvent lam.w A₀ (B i) : ℤ) : ℤ) : ℝ) ≤
        ((c r * s : ℤ) : ℝ) := by
      push_cast
      have e : ∑ i, (A r i : ℝ) * ((intEvent lam.w A₀ (B i) : ℝ) / s) =
          (∑ i, (A r i : ℝ) * (intEvent lam.w A₀ (B i) : ℝ)) / s := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [e, div_le_iff₀ hsR] at h
      exact h
    exact_mod_cast this
  refine ⟨?_, hdisj, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨f, hf, -⟩ := real_complete_of hbox hint hx
    exact le_antisymm (hf ▸ fracChromaticNumber_le f) h3
  · intro s hs z
    constructor
    · rintro ⟨lam, hlam⟩ r
      have := hsound s hs lam r
      simpa only [hlam] using this
    · intro hz
      -- `z / s ∈ P`, so `0 ≤ z ≤ s`
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs
      have hmem : Poly.Mem A c (fun i => (z i : ℝ) / s) := by
        intro r
        have h := hz r
        have h' : ((∑ i, A r i * z i : ℤ) : ℝ) ≤ ((c r * s : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at h'
        unfold Poly.val
        have e : ∑ i, (A r i : ℝ) * ((z i : ℝ) / s) = (∑ i, (A r i : ℝ) * z i) / s := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [e, div_le_iff₀ hsR]; exact h'
      have hb := hbox _ hmem
      have hz0 : ∀ i, 0 ≤ z i := fun i => by
        have := (hb i).1
        have : (0 : ℝ) ≤ z i := by
          have := mul_nonneg this hsR.le; rwa [div_mul_cancel₀ _ hsR.ne'] at this
        exact_mod_cast this
      have hzs : ∀ i, z i ≤ s := fun i => by
        have := (hb i).2
        have : (z i : ℝ) ≤ s := by
          rw [div_le_one hsR] at this; exact this
        exact_mod_cast this
      obtain ⟨lam, hlam⟩ := hint s hs (fun i => (z i).toNat)
        (fun i => by
          have h1 := hzs i
          have h2 : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg (hz0 i)
          show (z i).toNat ≤ s
          omega)
        (fun r => by
          have : ∀ i, ((z i).toNat : ℤ) = z i := fun i => Int.toNat_of_nonneg (hz0 i)
          simp only [this]; exact hz r)
      exact ⟨lam, fun i => by rw [hlam i]; exact Int.toNat_of_nonneg (hz0 i)⟩
  · intro x
    constructor
    · rintro ⟨f, hf, hfx⟩
      have := hreal f hf
      have e : (fun i => eventMass f.w A₀ (B i)) = x := funext hfx
      rwa [e] at this
    · exact fun hx => real_complete_of hbox hint hx

end

/-- A system whose solutions read exactly the points of a polytope gives an exact
representation. -/
theorem exact_of_sys {A : R → Fin m → ℤ} {c : R → ℤ} (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E]
    [DecidableEq E] (Y : Sectors.Sys W C E) (v : Fin m → W)
    (hs : ∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (σ : Ω → W → Bool), Y.Meets p σ →
      Poly.Mem A c (fun i => ∑ o ∈ univ.filter (fun o => σ o (v i) = true), p o))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) → ∃ σ : Fin s → W → Bool, (∀ k, Y.Ok (σ k)) ∧
        (∀ e, (univ.filter fun k => σ k (Y.eqn e).1 = true).card =
          (univ.filter fun k => σ k (Y.eqn e).2 = true).card) ∧
        ∀ i, (univ.filter fun k => σ k (v i) = true).card = z i) :
    Exact A c (Sectors.graph Y) Sectors.markA (fun i => Sectors.markB (v i)) := by
  refine exact_of hne hbox (fun i => TableSystem.mark_disjoint (by simp) _ _) ?_ ?_ ?_
  · have := card_le_fracChromaticNumber_of_isClique
      ((Sectors.tabs Y).tableSet_isClique Sectors.anchor)
    rw [TableSystem.tableSet_card] at this
    exact_mod_cast this
  · intro f hf
    obtain ⟨Ω, _, p, σ, hm, hx⟩ := (Sectors.transfer_real Y
      (fun w => eventMass f.w Sectors.markA (Sectors.markB w))).1 ⟨f, hf, fun _ => rfl⟩
    have := hs Ω p σ hm
    simpa only [hx] using this
  · intro s h1 z hz hA
    obtain ⟨σ, hok, heq, hcount⟩ := hc s h1 z hz hA
    obtain ⟨lam, hlam⟩ := Sectors.transfer_int Y σ hok heq
    exact ⟨lam, fun i => by rw [hlam, hcount]⟩

/-- **Programs give graphs.**  A count program whose solutions read exactly the points of a
polytope gives an exact representation with `χ_f = 3` and size linear in the program. -/
theorem exact_of_prog {A : R → Fin m → ℤ} {c : R → ℤ} (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {V : Type} [Fintype V] [DecidableEq V] (P : Count.Prog V) (v : Fin m → V)
    (hs : ∀ u : V → ℝ, P.Sol 1 u → Poly.Mem A c (fun i => u (v i)))
    (hc : ∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℕ, (∀ i, z i ≤ s) →
      (∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) → ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (A₀ : Finset W)
      (B : Fin m → Finset W), Exact A c G A₀ B ∧ Fintype.card W = cost P := by
  refine ⟨_, _, _, _, _, _, exact_of_sys hne hbox (SectorProg.sys P)
    (fun i => SectorProg.wv (v i)) ?_ ?_, ?_⟩
  · intro Ω _ p σ hm
    exact hs _ (SectorProg.sound P hm)
  · intro s h1 z hz hA
    obtain ⟨u, hu, huz⟩ := hc s h1 z hz hA
    obtain ⟨hok, heq, hcount⟩ := SectorProg.complete P hu
    exact ⟨fun t => SectorProg.trial P u t, hok, heq, fun i => by rw [hcount, huz]⟩
  · rw [Sectors.card_vertices]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, cost]
    ring

/-- **Polytopes at base three.**  Theorem C of Paper I with `χ_f = 3` in place of `6`
(marks of one vertex, no degree bound). -/
theorem polytope3 (A : R → Fin m → ℤ) (c : R → ℤ) (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (A₀ : Finset W)
      (B : Fin m → Finset W), Exact A c G A₀ B := by
  classical
  obtain ⟨W, i1, i2, G, A₀, B, h, -⟩ := exact_of_prog hne hbox (Count.binProg A c) (Count.bxv A c)
    (fun u hu r => by simpa [Poly.val] using Count.binProg_sound A c hu r)
    (fun s _ z hz hA => Count.binProg_complete A c z hz hA)
  exact ⟨W, i1, i2, G, A₀, B, h⟩

end FracDenom.Base3
