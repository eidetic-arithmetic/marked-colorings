/-
At weight three read the complete law of trials on the anchor, including
all correlations between wires. The same statement survives degree reduction.
-/
import FracDenom.Law

open Finset
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace FracDenom.Direct
open Sectors
variable {W C E Ω : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E)

lemma selected_bits {φ : T W C → Fin 3} (hc : (system Y).Consistent φ)
    (ha : φ anchor = 0) : FracDenom.bits beta (TableSystem.selSet φ) = trial φ := by
  funext w
  have he := val_true_iff (φ anchor) (bit φ (.inl w))
  simp only [ha,true_and] at he
  apply Bool.eq_iff_iff.mpr
  simp only [FracDenom.bits,decide_eq_true_eq,TableSystem.mem_selSet,beta,trial,
    row_val (base_consistent hc),ha,he]

theorem decode_law (f : FracColoring (graph Y)) (hf : f.weight = 3) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (σ : A → W → Bool),
      Y.Meets p σ ∧ anchorLaw f alpha beta = law p σ := by
  have hf' : f.weight = (↑(3 : ℕ) : ℝ) := by simpa
  let μ := fun φ : T W C → Fin 3 => f.w (TableSystem.selSet φ) / (↑(3 : ℕ) : ℝ)
  have hb : (system Y).Balanced μ := (system Y).balanced_of_optimal (by norm_num) f hf'
  refine ⟨_,_,_,_,(sound hb).1,?_⟩
  funext k
  unfold anchorLaw law
  rw [(system Y).sum_w_eq_sum_sel f hf']
  refine sum_congr rfl fun φ _ => ?_
  have he : alpha ∈ TableSystem.selSet φ ↔ φ anchor = 0 := TableSystem.mem_selSet
  by_cases h : f.w (TableSystem.selSet φ) = 0
  · simp [prob,μ,h]
  have hc : (system Y).Consistent φ := by
    by_contra hh
    exact (div_ne_zero h (by norm_num : (↑(3 : ℕ) : ℝ) ≠ 0)) (hb.consistent φ hh)
  by_cases ha : φ anchor = 0
  · simp only [observe,he,ha,↓reduceIte,selected_bits Y hc ha,prob,μ]
    push_cast; ring
  · simp [observe,he,ha,prob]

lemma lift_bits (τ : W → Bool) :
    FracDenom.bits beta (TableSystem.selSet (lift Y τ 0)) = τ := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [FracDenom.bits,decide_eq_true_eq,TableSystem.mem_selSet,beta]
  change Sectors.val 0 (τ w) false = 1 ↔ τ w = true
  cases τ w <;> decide

variable [Fintype Ω] {p : Ω → ℝ} {σ : Ω → W → Bool}

theorem encode_law (hm : Y.Meets p σ) :
    ∃ f : FracColoring (graph Y), f.weight = 3 ∧ anchorLaw f alpha beta = law p σ := by
  let J := fun q : Ω × Fin 3 => TableSystem.selSet (lift Y (σ q.1) q.2)
  let x := fun q : Ω × Fin 3 => p q.1
  have hi (q) (hq : x q ≠ 0) : (graph Y).IsIndepSet (J q : Set (V W C)) :=
    (system Y).selSet_indep (lift_consistent Y (hm.ok _ hq) _)
  have hc (v : V W C) : 1 ≤ ∑ i ∈ univ.filter (fun i => v ∈ J i), x i := by
    simp only [J,x,TableSystem.mem_selSet,lift_hit Y p σ hm.count,hm.total,le_refl]
  obtain ⟨f,hf,he⟩ := frac_of_family J x (fun _ => hm.nonneg _) hi hc
  refine ⟨f,?_,?_⟩
  · rw [hf,Fintype.sum_prod_type]
    simp only [x,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← Finset.mul_sum,hm.total,mul_one]
    norm_num
  · funext k
    rw [anchorLaw,he,Fintype.sum_prod_type,law]
    refine sum_congr rfl fun i _ => ?_
    have ha (r : Fin 3) : alpha ∈ J (i,r) ↔ r = 0 := TableSystem.mem_selSet
    simp only [Fin.sum_univ_three,observe,ha]
    simp [x,J,lift_bits]

theorem decode_law4 (f : FracColoring (graph4 Y)) (hf : f.weight = 3) :
    ∃ (A : Type) (_ : Fintype A) (q : A → ℝ) (τ : A → W → Bool),
      Y.Meets q τ ∧ anchorLaw f (a4 Y) (b4 Y) = law q τ := by
  obtain ⟨A,j,q,τ,hm,he⟩ := decode_law Y (PortChain.projectFrac _ f hf)
    (PortChain.projectFrac_weight _ f hf)
  refine ⟨A,j,q,τ,hm,Eq.trans ?_ he⟩
  symm
  exact law_push _ _ (PortChain.project (graph Y)) rfl
    (fun A => by simp [a4,PortChain.first,PortChain.project])
    (fun A i => by simp [b4,PortChain.first,PortChain.project])

theorem encode_law4 (hm : Y.Meets p σ) :
    ∃ f : FracColoring (graph4 Y), f.weight = 3 ∧
      anchorLaw f (a4 Y) (b4 Y) = law p σ := by
  obtain ⟨f,hf,hl⟩ := encode_law Y hm
  refine ⟨PortChain.liftFrac _ Sectors.tri Sectors.tri_zero (tri_adj Y) f,
    (PortChain.liftFrac_weight _ _ _ _ _).trans hf,Eq.trans ?_ hl⟩
  exact law_push _ _ (ColoringTransport.preSet (PortChain.read (graph Y) Sectors.tri)) rfl
    (fun A => by simp [a4,PortChain.first])
    (fun A i => by simp [b4,PortChain.first])

theorem law_iff (hn : ∀ i, 0 ≤ p i) :
    (∃ f : FracColoring (graph4 Y), f.weight = 3 ∧
      anchorLaw f (a4 Y) (b4 Y) = law p σ) ↔ Y.Meets p σ := by
  constructor
  · rintro ⟨f,hf,he⟩
    obtain ⟨A,_,q,τ,hq,ht⟩ := decode_law4 Y f hf
    exact hq.sameLaw hn (ht.symm.trans he)
  · exact encode_law4 Y

end FracDenom.Direct
