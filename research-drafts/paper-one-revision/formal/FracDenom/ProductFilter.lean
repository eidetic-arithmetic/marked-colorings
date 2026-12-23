/-
Adding arbitrary edges to a palette product simply deletes
individual generators on the threshold line.
-/
import FracDenom.ProductSimplex
import FracDenom.SwitchAntichain

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I R Ω : Type} {p k t : ℕ} {P : I → Layer p k} {H : SimpleGraph (Point P)}

def Allows (H : SimpleGraph (Point P)) (i : I) :=
  ∀ ⦃v w⦄, H.Adj v w → Disjoint (v i).val (w i).val

def Enabled (H : SimpleGraph (Point P)) (i : I) := Exact (P i) ∧ Allows H i

variable [Fintype I] [DecidableEq I] [Nonempty I] [CommSemiring R]

omit [Nonempty I] in
theorem Form.support {w : Finset (Point P) → R} {c : I → R} (e : Form P w c)
    (hc : ∀ i, c i ≠ 0 → Allows H i) {J : Finset (Point P)} (hw : w J ≠ 0) :
    H.IsIndepSet ↑J := by
  have hm : ∑ z : Name P, c z.1 * (if column z = J then 1 else 0) ≠ 0 := by
    rw [← show _ = _ from e (fun A => if A = J then 1 else 0)]
    simpa [mul_ite] using hw
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hm
  have h : column z = J := by by_contra he; simp [he] at hz
  simp only [h,ite_true,mul_one] at hz
  subst J
  exact fun _ ha _ hb _ he => Finset.disjoint_left.mp (hc z.1 hz he)
    (mem_column.mp ha) (mem_column.mp hb)

omit [Nonempty I] in
theorem Form.allows (h : Ratio p k) {w : Finset (Point P) → R} {c : I → R}
    (e : Form P w c) (hc : ∀ J, w J ≠ 0 → H.IsIndepSet ↑J) {i} (hi : c i ≠ 0) :
    Allows H i := by
  intro u v a
  apply Finset.disjoint_left.mpr
  intro b hu hv
  let z : Name P := ⟨i,b⟩
  have hm : w (column z) ≠ 0 := (e.coeff h z).symm ▸ hi
  exact hc _ hm (mem_column.mpr hu) (mem_column.mpr hv) a.ne a

theorem stack_extension {m : I → ℕ} (hs : amount P m = k*t)
    (hc : ∀ i, m i ≠ 0 → Allows H i) :
    ∃ f : Fold H (Copies P m) (k*t), Form P f.mult m := by
  have he : ∀ ⦃v w⦄, H.Adj v w → Disjoint (block m v) (block m w) := by
    intro v w e
    apply Finset.disjoint_left.mpr
    intro z hv hw
    exact Finset.disjoint_left.mp (hc _ (Nat.ne_of_gt z.2.pos) e)
      (mem_filter.mp hv).2 (mem_filter.mp hw).2
  let q : Fold H (Copies P m) (k*t) := ⟨block m,fun v => (block_size m v).trans hs,he⟩
  refine ⟨q,?_⟩
  exact mult_form (f := stack P m hs) (m := m) (Equiv.refl _) (fun _ _ => stack_mem hs _ _)

variable (h : Ratio p k) (hH : graph P ≤ H)
include h hH

theorem filtered_integer (w : Finset (Point P) → ℕ) :
    (∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold H Ω (k*t)),
      Fintype.card Ω = p*t ∧ f.mult = w) ↔
    ∃ m : I → ℕ, (∀ i, m i ≠ 0 → Enabled H i) ∧ amount P m = k*t ∧ Form P w m := by
  constructor
  · rintro ⟨Ω,j,l,f,hn,rfl⟩
    obtain ⟨m,he,hm,hf⟩ := (integer (P := P) (t := t) h f.mult).mp
      ⟨Ω,j,l,f.pull id (fun _ _ e => hH e),hn,rfl⟩
    have hi (J) (e : f.mult J ≠ 0) : H.IsIndepSet ↑J := by
      obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero e)
      rw [← (mem_filter.mp ho).2]
      exact f.indep o
    exact ⟨m,fun i e => ⟨he i e,hf.allows h hi e⟩,hm,hf⟩
  · rintro ⟨m,he,hm,hf⟩
    obtain ⟨q,hq⟩ := stack_extension (H := H) hm (fun i e => (he i e).2)
    exact ⟨_,inferInstance,inferInstance,q,(copies_size ..).trans
      (exact_total m h (fun i e => (he i e).1) hm),hq.ext hf⟩

theorem filtered_simplex (w : Finset (Point P) → ℝ) :
    (∃ f : FracColoring H, f.weight = (p:ℝ)/k ∧ f.w = w) ↔
    ∃! c, Weights P c ∧ (∀ i, c i ≠ 0 → Allows H i) ∧ Form P w c := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨c,hc,he⟩ := face h (f.relax hH) hf
    have e : Form P f.w c := he
    exact ⟨c,⟨hc,fun _ hi => e.allows h (fun J hm => by
      by_contra hn; exact hm (f.indep J hn)) hi,e⟩,fun _ hd => hd.2.2.unique h e⟩
  · rintro ⟨c,⟨hc,ha,he⟩,_⟩
    obtain ⟨f,hf,ef⟩ := hc.realize h.den
    let q : FracColoring H := ⟨f.w,f.nonneg,fun J hm => by
      by_contra hn; exact hm (ef.support ha hn),f.cover⟩
    exact ⟨q,hf,ef.ext he⟩

theorem filter_tight (f : FracColoring H) (hf : f.weight = (p:ℝ)/k) (v : Point P) :
    f.TightAt v := by
  have : NeZero p := ⟨(h.den.trans h.lt).ne'⟩
  exact tight h P (f.relax hH) hf v

end FracDenom.Palettes
