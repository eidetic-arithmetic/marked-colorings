/-
The exact marginal polytope and its cone. We keep the improved
schedule separate for the equality cases of the covering problem.
-/
import FracDenom.GirthSchedule
import FracDenom.ColoringTransport

open Finset SimpleGraph
namespace FracDenom.Girth
open ColoringTransport

variable {V P : Type} {n p : ℕ} {R : SimpleGraph P} {G : SimpleGraph (Point P n)}

structure Valid (R : SimpleGraph V) (w : Finset V → ℝ) : Prop where
  nn : ∀ I, 0 ≤ w I
  support : ∀ I, w I ≠ 0 → R.IsIndepSet (I : Set V)

def Margins [Fintype V] [DecidableEq V] (R : SimpleGraph V) (t : ℝ) (x : V → ℝ) :=
  ∃ w : Finset V → ℝ, Valid R w ∧ ∑ I, w I = t ∧ ∀ v, cov w v = x v

def Demand [Fintype V] [DecidableEq V] (R : SimpleGraph V) (t : ℝ) (b : V → ℝ) :=
  ∃ x, Margins R t x ∧ ∀ v, b v ≤ x v

variable [Fintype P] [DecidableEq P]

def Schedule.column {a : P → ℕ} (s : Schedule R n a) (i : Fin n) :=
  univ.filter (fun v => i ∈ s.colors v)

omit [DecidableEq P] in
theorem Schedule.indep {a : P → ℕ} (s : Schedule R n a) (i : Fin n) :
    R.IsIndepSet (s.column i : Set P) := by
  intro v hv w hw _ he
  exact Finset.disjoint_left.mp (s.separate he) (mem_filter.mp hv).2 (mem_filter.mp hw).2

theorem Schedule.sum {a : P → ℕ} (s : Schedule R n a) (v : P) :
    ∑ i, (if v ∈ s.column i then (1:ℝ) else 0) = a v := by
  rw [sum_boole]
  have he : univ.filter (fun i => v ∈ s.column i) = s.colors v := by
    ext; simp [column]
  rw [he,s.size]

theorem aggregate (hn : 0 < n) {w : Finset (Point P n) → ℝ} (h : Valid G w)
    (a : Finset (Point P n) → P → ℕ)
    (hs : ∀ I : Finset (Point P n), G.IsIndepSet (I : Set (Point P n)) → Nonempty (Schedule R n (a I))) :
    ∃ u : Finset P → ℝ, Valid R u ∧ ∑ J, u J = ∑ I, w I ∧
      ∀ v, n*cov u v = ∑ I, w I * (a I v:ℝ) := by
  classical
  let F (j : Fin n) (I : Finset (Point P n)) :=
    if hi : G.IsIndepSet (I : Set (Point P n)) then (hs I hi).some.column j else ∅
  let u (J : Finset P) := (∑ j, pushW (F j) w J) / n
  have val (φ : Finset P → ℝ) :
      (n:ℝ) * ∑ J, u J * φ J = ∑ I, w I * ∑ j, φ (F j I) := by
    unfold u
    simp_rw [div_mul_eq_mul_div,← sum_div]
    rw [mul_div_cancel₀ _ (by positivity)]
    simp_rw [Finset.sum_mul]
    rw [sum_comm]
    simp_rw [sum_pushW]
    rw [sum_comm]
    simp_rw [mul_sum]
  refine ⟨u,⟨fun J => div_nonneg (sum_nonneg fun _ _ => pushW_nonneg _ h.nn _) (by positivity),
    ?_⟩,?_,?_⟩
  · intro J hj
    by_contra hJ
    apply hj
    unfold u
    rw [sum_eq_zero,zero_div]
    intro j _
    apply pushW_eq_zero
    intro I hi
    by_contra hi'
    apply hJ
    rw [← hi]
    simp only [F,dite_eq_left (h.support I hi')]
    exact Schedule.indep ..
  · apply mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity)
    simpa [mul_sum,sum_mul,mul_comm] using val (fun _ => 1)
  · intro v
    rw [cov_eq_mul,val]
    apply sum_congr rfl
    intro I _
    by_cases hi : w I = 0
    · simp [hi]
    simp only [F,dite_eq_left (h.support I hi),Schedule.sum]

theorem sum_cov (w : Finset (Point P n) → ℝ) (v : P) :
    ∑ i : Fin n, cov w (v,i) = ∑ I, w I * (count I v:ℝ) := by
  simp_rw [cov_eq_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro I _
  rw [← mul_sum,sum_boole]
  rfl

variable (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))

include h in
theorem Links.copy {t : ℝ} {x : P → ℝ} (he : Margins R t x) :
    Margins G t (x ∘ Prod.fst) := by
  obtain ⟨w,hw,ht,hx⟩ := he
  refine ⟨pushW (preSet Prod.fst) w,⟨pushW_nonneg _ hw.nn,?_⟩,?_,?_⟩
  · intro J hj
    by_contra hJ
    apply hj
    apply pushW_eq_zero
    intro I hi
    by_contra hi'
    exact hJ (hi ▸ preSet_indep _ h.projects (hw.support I hi'))
  · simpa [ht] using sum_pushW (preSet (Prod.fst : Point P n → P)) w (fun _ => 1)
  · intro v
    rw [cov_pushW,Function.comp_apply,← hx,cov_eq_mul]
    simp only [mem_preSet]

include h hp hn C

theorem Links.average {t : ℝ} {y : Point P n → ℝ} (he : Margins G t y) :
    Margins R t (fun v => (∑ i, y (v,i))/n) := by
  obtain ⟨w,hw,ht,hy⟩ := he
  obtain ⟨u,hu,h₁,h₂⟩ := aggregate hn hw count (fun _ => h.exact hp hn C)
  refine ⟨u,hu,h₁.trans ht,fun v => ?_⟩
  simp_rw [← hy]
  rw [sum_cov,← h₂,mul_div_cancel_left₀ _ (by positivity)]

theorem Links.margins (t : ℝ) (x : P → ℝ) :
    Margins R t x ↔ Margins G t (x ∘ Prod.fst) := by
  refine ⟨h.copy,fun he => ?_⟩
  simpa [mul_div_cancel_left₀ _ (show (n:ℝ) ≠ 0 by positivity)] using h.average hp hn C he

theorem Links.demand (t : ℝ) (b : P → ℝ) :
    Demand R t b ↔ Demand G t (b ∘ Prod.fst) := by
  constructor
  · rintro ⟨x,hx,hb⟩
    exact ⟨_,h.copy hx,fun v => hb v.1⟩
  · rintro ⟨x,hx,hb⟩
    refine ⟨_,h.average hp hn C hx,fun v => (le_div_iff₀ (by positivity)).mpr ?_⟩
    simpa [mul_comm] using sum_le_sum (s := univ) (fun i _ => hb (v,i))

end FracDenom.Girth
