/-
For every sufficiently large vertex count, every optimal palette is an
atom for a superexponentially long initial interval of positive orders.
The graphs are connected and triangle-covered with maximum degree four.
-/
import FracDenom.TightPart
import FracDenom.AppendTriangle
import FracDenom.MassAsymptotic
import FracDenom.ScaleBudget

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V W Ω : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s n q : ℕ}

lemma Retracts.least (h : Retracts G H) (s n : ℕ) : LeastFold H s n ↔ LeastFold G s n := by
  simp only [LeastFold,h.fold]

lemma Retracts.first (h : Retracts G H) (q : ℕ) : FirstFold H q ↔ FirstFold G q := by
  simp only [FirstFold,TightFold,h.fold,h.chi]

theorem Fold.atom_at_first [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω q)
    (hχ : fracChromaticNumber G = 3) (hc : Fintype.card Ω = 3*q) (hf : FirstFold G q) :
    f.Atom := by
  have hq := hf.1
  refine ⟨by omega,fun S t ht hp => ?_⟩
  have hh := (f.whole.sdiff ht (subset_univ _)).lower_three hχ
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hh
  have hl := ht.lower_three hχ
  have hs := card_le_univ S
  have he : S.card = 3*t := by omega
  have hqt : q ≤ t := hf.2.2 t (by omega) ⟨S.card,ht.hasFold,by simp [hχ,he]⟩
  exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)

/-- The same graph works down to the first positive fold. -/
structure AtomInterval (G : SimpleGraph V) (q : ℕ) : Prop where
  geom : Extensible G
  chi : fracChromaticNumber G = 3
  first : FirstFold G q
  price : ∀ t, LeastFold G t (if q ∣ t then 3*t else 3*t+1)
  indivisible : ∀ s, 0 < s → s ≤ q →
    ∀ n, LeastFold G s n → ∀ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
    ∀ f : Fold G A s, Fintype.card A = n → f.Atom

theorem atom_interval (he : Extensible G) (hχ : fracChromaticNumber G = 3)
    (hf : FirstFold G q) (hp : ∀ t, LeastFold G t (if q ∣ t then 3*t else 3*t+1)) :
    AtomInterval G q := by
  obtain ⟨a,-⟩ := he.tip
  refine ⟨he,hχ,hf,hp,fun s hs hsq n hn A j k f hc => ?_⟩
  have h : Fintype.card A = if q ∣ s then 3*s else 3*s+1 :=
    hc.trans (le_antisymm (hn.2 _ (hp s).1) ((hp s).2 _ hn.1))
  rcases hsq.eq_or_lt with rfl|lt
  · exact f.atom_at_first hχ (by simpa using h) hf
  · have hnd : ¬ q ∣ s := fun hd => lt.not_ge (Nat.le_of_dvd hs hd)
    exact f.atom_before_first a hχ (by simpa [hnd] using h) hf lt

theorem AtomInterval.before (h : AtomInterval G q) (hs : 0 < s) (hlt : s < q) :
    LeastFold G s (3*s+1) ∧
    ∀ (A : Type) (_ : Fintype A) (_ : DecidableEq A), ∀ f : Fold G A s,
      Fintype.card A = 3*s+1 → f.Atom := by
  have hnd : ¬ q ∣ s := fun hd => hlt.not_ge (Nat.le_of_dvd hs hd)
  have hm : LeastFold G s (3*s+1) := by simpa [hnd] using h.price s
  exact ⟨hm,h.indivisible s hs hlt.le _ hm⟩

open Base3 Direct

theorem atom_interval_at (q N : ℕ) (hq : 0 < q)
    (hfit : 189648000 * forcingSize q + 2 ≤ (N : ℝ)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U),
      Fintype.card U = N ∧ AtomInterval H q := by
  obtain ⟨V,i,j,G,a,v,h,hcard⟩ := range_forcing 1 q q hq hq
  have hs : Fintype.card V + 2 ≤ N := by
    have : (Fintype.card V : ℝ) + 2 ≤ N := by linarith
    exact_mod_cast this
  have he : Extensible G := ⟨h.connected,h.triangles,h.degree,a,h.left.le⟩
  obtain ⟨U,k,l,H,hU,hH,hr⟩ := he.pad (N-Fintype.card V) (by omega)
  have hc := Nat.coprime_one_left q
  refine ⟨U,k,l,H,by omega,atom_interval hH (hr.chi.trans h.chi) ?_ ?_⟩
  · exact (hr.first _).mpr (first_of_multiples hq (h.tight hq hc))
  · exact fun t => (hr.least _ _).mpr (h.folds hq hc le_rfl t)

theorem large_atoms (N : ℕ) (hN : (4 * 1600000000)^2 ≤ N) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : SimpleGraph U) (L : ℕ),
      Fintype.card U = N ∧ AtomInterval H (L+1) ∧ 0 < L ∧
      (N : ℝ) * Real.log N / 12800000000 ≤ Real.log L := by
  obtain ⟨L,hp,hc,he⟩ := large_scale 189648000 1600000000 N (by decide) hN
  obtain ⟨U,i,j,H,hU,hH⟩ := atom_interval_at (L+1) N (by omega) (by push_cast at hc; exact hc)
  refine ⟨U,i,j,H,L,hU,hH,hp,?_⟩
  norm_num at he
  exact he

/-- An indecomposable palette can also be one symbol above the minimum
of a graph that admits an ordinary three-coloring. -/
theorem Direct.RangeForces.atom {a v : V} {L : ℕ} (h : RangeForces G a v 1 1 L)
    (hs : 0 < s) (hl : s ≤ L) :
    LeastFold G s (3*s) ∧ ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (f : Fold G A s), Fintype.card A = 3*s+1 ∧ f.joint a v = 0 ∧ f.Atom := by
  obtain ⟨A,i,j,f,hc,he⟩ := h.box s hs hl 0 (fun _ => Nat.zero_le _)
  have hz : f.joint a v = 0 := he ()
  refine ⟨by simpa using h.folds (by decide) (by decide) (hs.trans_le hl) s,
    A,i,j,f,hc,hz,f.atom_of_no_tight a h.chi hc ?_⟩
  intro T t ht hp hT
  have ho : Occurs G a (single v) t (3*t) (fun _ => 0) :=
    ⟨T,inferInstance,inferInstance,ht.toFold,(Fintype.card_coe _).trans hT,
      fun _ => ht.joint_zero hz⟩
  have hx := (h.exact (by decide) (by decide) hp 0).mp ho
  omega

end FracDenom
