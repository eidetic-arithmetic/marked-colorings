/-
Extension by zero on the optimal face. An inverse reads one
representative per fiber. Symbol names survive on every tight palette.
-/
import FracDenom.GirthRigid
import FracDenom.FoldBound

open Finset SimpleGraph
namespace FracDenom.Girth
open ColoringTransport
variable {P V W Ω : Type} {p n s : ℕ}
    {R : SimpleGraph P} {G : SimpleGraph (Point P n)}

theorem Links.touches (h : Links R p G) (hp : 0 < p) (hn : 0 < n)
    {v w : P} (he : R.Adj v w) :
    ∃ i j : Fin n, G.Adj (v,i) (w,j) := by
  have hu : (univ : Finset (Fin n)).card = n := by simp
  obtain ⟨i,_,j,_,e⟩ := h.hit he univ univ (hu.symm ▸ hn)
    (by rw [hu]; exact Nat.le_mul_of_pos_left _ (by positivity)) (by rw [hu]; omega)
  exact ⟨i,j,e⟩

theorem inverse [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (F : Finset V → Finset W) (K : Finset W → Finset V) (w : Finset V → ℝ)
    (h : ∀ I, w I ≠ 0 → K (F I) = I) : pushW K (pushW F w) = w := by
  funext I
  have he := sum_pushW K (pushW F w) (fun A => if A = I then 1 else 0)
  rw [sum_pushW F w] at he
  have he' (A : Finset V) :
      w A * (if K (F A) = I then 1 else 0) = w A * (if A = I then 1 else 0) := by
    by_cases hw : w A = 0
    · simp [hw]
    · rw [h A hw]
  simp_rw [he'] at he
  simpa [mul_ite] using he

variable [Fintype P] [DecidableEq P]

def readAt (r : P → Fin n) (I : Finset (Point P n)) : Finset P :=
  univ.filter (fun v => (v,r v) ∈ I)

@[simp] theorem mem_readAt (r : P → Fin n) (I : Finset (Point P n)) (v : P) :
    v ∈ readAt r I ↔ (v,r v) ∈ I := by simp [readAt]

theorem left_inverse (r : P → Fin n) (w : Finset P → ℝ) :
    pushW (readAt r) (pushW (preSet Prod.fst) w) = w := by
  apply inverse
  intro I _
  ext
  simp

theorem right_inverse (r : P → Fin n) (w : Finset (Point P n) → ℝ)
    (h : ∀ I, w I ≠ 0 → ∀ v, Unanimous I v) :
    pushW (preSet Prod.fst) (pushW (readAt r) w) = w := by
  apply inverse
  intro I hi
  ext ⟨v,i⟩
  simp only [mem_preSet,mem_readAt]
  exact ⟨h I hi v _ _,h I hi v _ _⟩

theorem Links.read_indep (h : Links R p G) (hp : 0 < p) (hn : 0 < n)
    (r : P → Fin n) {I : Finset (Point P n)}
    (hi : G.IsIndepSet (I : Set (Point P n))) (ha : ∀ v, Unanimous I v) :
    R.IsIndepSet (readAt r I : Set P) := by
  intro v hv w hw _ he
  obtain ⟨i,j,hij⟩ := h.touches hp hn he
  exact hi (ha v _ _ ((mem_readAt ..).mp hv)) (ha w _ _ ((mem_readAt ..).mp hw)) hij.ne hij

variable (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))
include h hp hn C

theorem Links.face {t : ℝ} {b : P → ℝ} (he : ∀ v, ExactAt R t b v)
    (r : P → Fin n) {w : Finset (Point P n) → ℝ} (hw : Valid G w)
    (ht : ∑ I, w I = t) (hb : ∀ x, b x.1 ≤ cov w x) :
    Valid R (pushW (readAt r) w) ∧ (∑ I, pushW (readAt r) w I) = t ∧
      (∀ v, cov (pushW (readAt r) w) v = b v) ∧ pushW (preSet Prod.fst) (pushW (readAt r) w) = w := by
  subst t
  have hh (v) := h.rigid hp hn C hw hb (he v)
  have ha (I) (hi : w I ≠ 0) (v) := (hh v).2 I hi
  refine ⟨⟨pushW_nonneg _ hw.nn,?_⟩,?_,?_,right_inverse r w ha⟩
  · intro J hj
    by_contra hJ
    apply hj
    apply pushW_eq_zero
    intro I hI
    by_contra hi
    exact hJ (hI ▸ h.read_indep hp hn r (hw.support I hi) (ha I hi))
  · simpa using sum_pushW (readAt r) w (fun _ => 1)
  · intro v
    rw [cov_pushW,(hh v).1 (r v),cov_eq_mul]
    simp only [mem_readAt]

variable {t : ℝ} (hm : ∀ f : FracColoring R, f.weight = t → ∀ v, f.TightAt v)
include hm

theorem Links.real (r : P → Fin n) (f : FracColoring G) (hf : f.weight = t) :
    ∃ u : FracColoring R, u.weight = t ∧ u.w = pushW (readAt r) f.w ∧
      pushW (preSet Prod.fst) u.w = f.w := by
  have ha (I) (hi : f.w I ≠ 0) (v) :=
    (h.mark hp hn C (fun u hu => hm u hu v) f hf).2 I hi
  have hi (I) (hi : f.w I ≠ 0) : R.IsIndepSet (readAt r I : Set P) :=
    h.read_indep hp hn r (by by_contra h; exact hi (f.indep I h)) (ha I hi)
  let a (v : P) := (v,r v)
  have he (I) (_ : f.w I ≠ 0) (v) : v ∈ readAt r I ↔ a v ∈ I := mem_readAt ..
  exact ⟨frac f _ _ hi he,(frac_weight f _ _ hi he).trans hf,rfl,right_inverse _ _ ha⟩

theorem Links.named [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s)
    (hs : 0 < s) (ht : (Fintype.card Ω:ℝ)/s = t) :
    ∃ u : Fold R Ω s, ∀ x : Point P n, f.colors x = u.colors x.1 := by
  have he (v : P) (i j : Fin n) : f.colors (v,i) = f.colors (v,j) := by
    ext o
    have hpos : 0 < f.mult (f.cls o) :=
      card_pos.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have hy : (f.fractional hs).w (f.cls o) ≠ 0 := by
      unfold Fold.fractional; dsimp; positivity
    have ha := (h.mark hp hn C (fun u hu => hm u hu v) _ ((f.fractional_weight hs).trans ht)).2
      (f.cls o) hy
    rw [← f.mem_cls,← f.mem_cls]
    exact ⟨ha i j,ha j i⟩
  let k : Fin n := ⟨0,hn⟩
  refine ⟨⟨fun v => f.colors (v,k),fun v => f.size _,?_⟩,fun x => he x.1 _ _⟩
  intro v w e
  obtain ⟨i,j,hij⟩ := h.touches hp hn e
  rw [he v k i,he w k j]
  exact f.separate hij

end FracDenom.Girth
