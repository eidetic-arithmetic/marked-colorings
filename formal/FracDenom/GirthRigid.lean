/-
Equality cases for arbitrary demands, including a single tight mark.
-/
import FracDenom.GirthAverage
import FracDenom.ColorInduction

open Finset SimpleGraph
namespace FracDenom.Girth
open ColoringTransport

variable {V P : Type} [Fintype P] [DecidableEq P] {n p : ℕ}
    {R : SimpleGraph P} {G : SimpleGraph (Point P n)}

def ExactAt [Fintype V] [DecidableEq V] (R : SimpleGraph V) (t : ℝ) (b : V → ℝ) (v : V) :=
  ∀ x, Margins R t x → (∀ u, b u ≤ x u) → b v = x v

def Unanimous (I : Finset (Point P n)) (v : P) :=
  ∀ i j : Fin n, (v,i) ∈ I → (v,j) ∈ I

omit [Fintype P] in
theorem unanimous_of_eq {I : Finset (Point P n)} {v : P}
    (h : count I v = boost p n (count I v)) : Unanimous I v := by
  intro i j hi
  have hp : 0 < count I v := card_pos.mpr ⟨i,mem_slice.mpr hi⟩
  have hf : n ≤ count I v := le_of_not_gt fun h' => (partial_boost hp h' p).ne h
  have hu : slice I v = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_univ,Fintype.card_fin]; exact hf)
  exact mem_slice.mp (hu.symm ▸ mem_univ j)

variable (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))

include h hp hn C

theorem Links.rigid {w : Finset (Point P n) → ℝ} (hw : Valid G w)
    {b : P → ℝ} (hb : ∀ x, b x.1 ≤ cov w x)
    {v : P} (he : ExactAt R (∑ I, w I) b v) :
    (∀ i, b v = cov w (v,i)) ∧ ∀ I, w I ≠ 0 → Unanimous I v := by
  obtain ⟨u,hu,ht,hc⟩ := aggregate hn hw (fun I x => boost p n (count I x))
    (fun _ => h.scheduled hp hn C)
  have hs (x : P) (I : Finset (Point P n)) (_ : I ∈ univ) :
      w I * (count I x:ℝ) ≤ w I * (boost p n (count I x):ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (to_boost (count_le I x) _)) (hw.nn _)
  have ha (x : P) : ∑ i, cov w (x,i) ≤ n*cov u x := by
    rw [hc,sum_cov]
    exact sum_le_sum (hs x)
  have hd (x : P) : (n:ℝ)*b x ≤ ∑ i, cov w (x,i) := by
    simpa using sum_le_sum (s := univ) (fun i _ => hb (x,i))
  have ht' : b v = cov u v :=
    he _ ⟨u,hu,ht,fun _ => rfl⟩ fun x =>
      le_of_mul_le_mul_left ((hd x).trans (ha x)) (by positivity : (0:ℝ) < n)
  have eq : ∑ i, cov w (v,i) = n*cov u v :=
    (ha v).antisymm (ht' ▸ hd v)
  constructor
  · have e : ∑ _ : Fin n, b v = ∑ i, cov w (v,i) := by simp [eq,ht']
    exact fun i => (sum_eq_sum_iff_of_le fun i _ => hb (v,i)).mp e i (mem_univ _)
  · rw [sum_cov,hc] at eq
    intro I hi
    apply unanimous_of_eq (p := p)
    exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hi
      ((sum_eq_sum_iff_of_le (hs v)).mp eq I (mem_univ _)))

theorem Links.chi : fracChromaticNumber G = fracChromaticNumber R := by
  apply le_antisymm
  · obtain ⟨f,hf⟩ := exists_optimal R
    exact (fracChromaticNumber_le (pullFrac Prod.fst h.projects f)).trans_eq
      ((pullFrac_weight _ _ _).trans hf)
  · apply le_fracChromaticNumber
    intro f
    have hv : Valid G f.w := ⟨f.nonneg,fun I hi => by by_contra h; exact hi (f.indep I h)⟩
    have he : Demand G f.weight ((fun _ : P => (1:ℝ)) ∘ Prod.fst) :=
      ⟨_,⟨f.w,hv,rfl,fun _ => rfl⟩,f.cover⟩
    obtain ⟨x,⟨w,hw,ht,hx⟩,hc⟩ := (h.demand hp hn C _ _).mpr he
    let u : FracColoring R :=
      ⟨w,hw.nn,fun I hi => by by_contra h; exact hi (hw.support I h),
        fun v => (hc v).trans_eq (hx v).symm⟩
    exact (fracChromaticNumber_le u).trans_eq ht

theorem Links.mark {t : ℝ} {v : P}
    (hm : ∀ f : FracColoring R, f.weight = t → f.TightAt v)
    (f : FracColoring G) (hf : f.weight = t) :
    (∀ i, f.TightAt (v,i)) ∧ ∀ I, f.w I ≠ 0 → Unanimous I v := by
  have he : ExactAt R (∑ I, f.w I) (fun _ => 1) v := by
    rintro x ⟨w,hw,ht,hx⟩ hc
    let u : FracColoring R :=
      ⟨w,hw.nn,fun I hi => by by_contra h; exact hi (hw.support I h),
        fun v => (hc v).trans_eq (hx v).symm⟩
    exact (hm u (ht.trans hf)).symm.trans (hx _)
  have hv : Valid G f.w := ⟨f.nonneg,fun I hi => by by_contra h; exact hi (f.indep I h)⟩
  obtain ⟨he',hi⟩ := h.rigid hp hn C hv (b := fun _ => 1) f.cover he
  exact ⟨fun i => (he' i).symm,hi⟩

end FracDenom.Girth
