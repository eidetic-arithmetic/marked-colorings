/-
An integer interval with named extensions determines the real slice
when the two marks are tight. Only the marks need exact coverage.
-/
import FracDenom.BalanceVisible

open SimpleGraph Finset
namespace FracDenom.Balance
open Excess Halves LPBasis FixedTrim

variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {n k x y z j : ℕ}

theorem Named.bounds (h : Named G a b n k x y) [Fintype Ω] [DecidableEq Ω]
    (hn : Fintype.card Ω = n*j) (F : Fold G Ω (k*j)) :
    x*j ≤ F.joint a b ∧ F.joint a b ≤ y*j :=
  (h j hn ⟨F.colors a,F.size a⟩ ⟨F.colors b,F.size b⟩).mp ⟨F,rfl,rfl⟩

theorem Named.choice (h : Named G a b n k x y) (hn : 2*k ≤ n) (hy : y ≤ k)
    (hl : x ≤ z) (hu : z ≤ y) : ∃ F : Fold G (Fin n) k, F.joint a b = z := by
  have t : ∃ F : Fold G (Fin (n*1)) (k*1), F.joint a b = z := by
    obtain ⟨X,Y,e⟩ := can_meet (k := k*1) (Ω := Fin (n*1)) (by simp [hn])
      (show z ≤ k*1 by simpa using hu.trans hy)
    obtain ⟨F,ha,hb⟩ := (h 1 (Fintype.card_fin _) X Y).mpr (by simpa [e] using And.intro hl hu)
    exact ⟨F,by rw [Fold.joint,ha,hb]; exact e⟩
  exact (congrArg₂ (fun p q => ∃ F : Fold G (Fin p) q, F.joint a b = z)
    (Nat.mul_one n) (Nat.mul_one k)).mp t

theorem Named.available (h : Named G a b n k x y) (hn : 2*k ≤ n) (hx : x ≤ y)
    (hy : y ≤ k) : HasFold G k n :=
  ⟨Fin n,inferInstance,Fintype.card_fin n,⟨(h.choice hn hy le_rfl hx).choose⟩⟩

variable [Fintype V] [DecidableEq V]

def Mass (G : SimpleGraph V) (a b : V) (r z : ℝ) :=
  ∃ f : FracColoring G, f.weight = r ∧ eventMass f.w {a} {b} = z

theorem Named.mass (h : Named G a b n k x y) (hk : 0 < k) (hn : 2*k ≤ n)
    (hy : y ≤ k) (hl : x ≤ z) (hu : z ≤ y) :
    Mass G a b ((n:ℝ)/k) ((z:ℝ)/k) := by
  obtain ⟨F,e⟩ := h.choice hn hy hl hu
  exact ⟨F.fractional hk,by rw [F.fractional_weight,Fintype.card_fin],
    by rw [F.fractional_event,e]⟩

theorem Mass.between {r p q u : ℝ} (h : Mass G a b r p) (g : Mass G a b r q)
    (hl : p ≤ u) (hu : u ≤ q) : Mass G a b r u := by
  by_cases hh : p = q
  · exact (show p = u by linarith) ▸ h
  have hd : 0 < q-p := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) hh)
  let s := (q-u)/(q-p)
  let t := (u-p)/(q-p)
  have hs : 0 ≤ s := div_nonneg (by linarith) hd.le
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have he : s+t = 1 := by unfold s t; field_simp; ring
  have hv : s*p+t*q = u := by unfold s t; field_simp; ring
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := g
  let F : FracColoring G :=
    { w := fun I => s*f.w I+t*g.w I
      nonneg := fun I => add_nonneg (mul_nonneg hs (f.nonneg I)) (mul_nonneg ht (g.nonneg I))
      indep := fun I hI => by rw [f.indep I hI,g.indep I hI]; ring
      cover := fun i => by
        rw [sum_add_distrib,← mul_sum,← mul_sum]
        linarith [mul_le_mul_of_nonneg_left (f.cover i) hs,mul_le_mul_of_nonneg_left (g.cover i) ht] }
  refine ⟨F,?_,?_⟩
  · change (∑ I, (s*f.w I+t*g.w I)) = r
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    change s*f.weight+t*g.weight = r
    rw [hf,hg,← add_mul,he,one_mul]
  unfold eventMass F
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact (congrArg₂ (fun a b => s*a+t*b) ef eg).trans hv

theorem band_mix (a b : V) (p q : ℝ) : Mixtures
    (fun w => p ≤ eventMass w {a} {b} ∧ eventMass w {a} {b} ≤ q) := by
  rintro f g ⟨fl,fu⟩ ⟨gl,gu⟩ u v hu hv e
  unfold eventMass at *
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact ⟨calc
    p = u*p + v*p := by rw [← add_mul,e,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left fl hu) (mul_le_mul_of_nonneg_left gl hv),
    calc
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left fu hu) (mul_le_mul_of_nonneg_left gu hv)
    _ = q := by rw [← add_mul,e,one_mul]⟩


theorem Named.slice (h : Named G a b n k x y) (hk : 0 < k)
    (f : FracColoring G) (hf : f.weight = (n:ℝ)/k) (ha : f.TightAt a) (hb : f.TightAt b) :
    (x:ℝ)/k ≤ eventMass f.w {a} {b} ∧ eventMass f.w {a} {b} ≤ (y:ℝ)/k := by
  apply f.induction_at_weight hk hf (band_mix _ _ _ _)
  intro g H _ q hq _ hc
  have hn : ((k*q:ℕ):ℝ)*g.weight = ((n*q:ℕ):ℝ) := by
    rw [H.same,hf]; push_cast; field_simp
  obtain ⟨J,C,hJ,hl,hs,ht,he⟩ := cleared_list hc hn
  choose D hD hd using fun v => exists_subset_card_eq (hl v)
  let F : Fold G (Fin (n*q)) (k*q) := ⟨D,hd,fun _ _ h => (hs h).mono (hD _) (hD _)⟩
  have same (v : V) (hv : f.TightAt v) : F.colors v = C v :=
    eq_of_subset_of_card_le (hD v) ((ht v (H.tight v hv)).trans_le (hd v).ge)
  have e := count_histogram hJ he a b
  rw [← same a ha,← same b hb] at e
  obtain ⟨l,u⟩ := h.bounds (Fintype.card_fin _) F
  have l' : ((x*q:ℕ):ℝ) ≤ ((F.colors a ∩ F.colors b).card:ℝ) := by exact_mod_cast l
  have u' : ((F.colors a ∩ F.colors b).card:ℝ) ≤ ((y*q:ℕ):ℝ) := by exact_mod_cast u
  rw [← e] at l' u'
  push_cast at l' u'
  rw [div_le_iff₀ (by positivity : (0:ℝ) < k),le_div_iff₀ (by positivity : (0:ℝ) < k)]
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q)
    linarith only [l']
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < q)
  linarith only [u']

theorem Named.real (h : Named G a b n k x y) (hk : 0 < k) (hn : 2*k ≤ n)
    (hx : x ≤ y) (hy : y ≤ k)
    (ht : ∀ f : FracColoring G, f.weight = (n:ℝ)/k → f.TightAt a ∧ f.TightAt b) (z : ℝ) :
    Mass G a b ((n:ℝ)/k) z ↔ (x:ℝ)/k ≤ z ∧ z ≤ (y:ℝ)/k := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact h.slice hk f hf (ht f hf).1 (ht f hf).2
  exact fun hz => (h.mass hk hn hy le_rfl hx).between (h.mass hk hn hy hx le_rfl) hz.1 hz.2

end FracDenom.Balance
