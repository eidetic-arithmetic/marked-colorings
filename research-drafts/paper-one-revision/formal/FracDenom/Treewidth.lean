/-
Bounded treewidth: `χ_f` has denominator at most `exp (C_t N)`.

The local weights of `TreeGlue.lean` form a linear program with at most `(2^(t+1) + 1) N`
variables, counting one slack per vertex, whose rows have entries in `{-1, 0, 1}` and at most
`2^(t+2) + 1` nonzero entries.  Its optimum is `χ_f(G)`, and `LPBasis.exists_denominator` bounds
the denominator.

* `treewidth_denominator`: some denominator `q` satisfies
  `q² ≤ (2^(t+2) + 1) ^ ((2^(t+1) + 1) N)`;
* `treewidth_bound`: so `χ_f(G) = p / q` in lowest terms has `q ≤ exp (C_t N)`;
* `treewidth_increase`: a positive one-edge increase is at least `exp (-(C_t + C_(t+1)) N)`.
-/
import FracDenom.TreeGlue
import FracDenom.LPBasis

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace Tree

variable {V : Type} [Fintype V] [DecidableEq V]

section LP

variable (G : SimpleGraph V) (B : V → Finset V) (rk : V → ℕ) (par : V → V) (r : V)

/-- An independent subset of a bag. -/
abbrev Cell := {c : V × Finset V // c.2 ⊆ B c.1 ∧ G.IsIndepSet (c.2 : Set V)}

open Classical in
noncomputable instance : Fintype (Cell G B) := Subtype.fintype _

/-- Variables: a weight for each independent subset of a bag, and a slack for each vertex. -/
abbrev Col := Cell G B ⊕ V

/-- The constraints: consistency with the parent, and coverage. -/
def mat : (V × Finset V) ⊕ V → Col G B → ℤ
  | Sum.inl (v, U), Sum.inl c => if (rk v ≠ 0 ∧ U ⊆ X B v) ∧ c.1.2 ∩ X B v = U then
      (if c.1.1 = v then 1 else 0) - (if c.1.1 = par v then 1 else 0) else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr v, Sum.inl c => if c.1.1 = v ∧ v ∈ c.1.2 then 1 else 0
  | Sum.inr v, Sum.inr w => if w = v then -1 else 0

def rhs : (V × Finset V) ⊕ V → ℤ
  | Sum.inl _ => 0
  | Sum.inr _ => 1

/-- The objective: the total weight at the first vertex. -/
def cost : Col G B → ℤ
  | Sum.inl c => if c.1.1 = r then 1 else 0
  | Sum.inr _ => 0

variable {G B}

open Classical in
/-- The weights as a function on all sets. -/
noncomputable def ext (x : Col G B → ℝ) (v : V) (S : Finset V) : ℝ :=
  if h : S ⊆ B v ∧ G.IsIndepSet (S : Set V) then x (Sum.inl ⟨(v, S), h⟩) else 0

lemma sum_ext (x : Col G B → ℝ) (F : V → Finset V → ℝ) :
    ∑ c : Cell G B, F c.1.1 c.1.2 * x (Sum.inl c) = ∑ v, ∑ S, F v S * ext x v S := by
  classical
  rw [← Fintype.sum_prod_type (f := fun c : V × Finset V => F c.1 c.2 * ext x c.1 c.2)]
  let g : V × Finset V → ℝ := fun c => F c.1 c.2 * ext x c.1 c.2
  have h1 : ∀ c : Cell G B,
      F c.1.1 c.1.2 * x (Sum.inl c) = g c.1 := fun c => by
    show _ = F c.1.1 c.1.2 * ext x c.1.1 c.1.2
    rw [ext, dite_eq_left c.2]
  rw [Finset.sum_congr rfl fun c _ => h1 c]
  have h2 : ∑ c ∈ univ.filter (fun c : V × Finset V => c.2 ⊆ B c.1 ∧ G.IsIndepSet (c.2 : Set V)),
      g c = ∑ c : Cell G B, g c.1 := Finset.sum_subtype _ (fun c => by simp) g
  rw [← h2]
  refine Finset.sum_filter_of_ne fun c _ hc => ?_
  by_contra hn
  exact hc (by show F c.1 c.2 * ext x c.1 c.2 = 0; rw [ext, dite_eq_right hn, mul_zero])

lemma ext_nonneg {x : Col G B → ℝ} (hx : ∀ c, 0 ≤ x c) (v : V) (S : Finset V) :
    0 ≤ ext x v S := by
  unfold ext; split_ifs; exacts [hx _, le_rfl]

variable {rk par}

/-- The consistency row. -/
lemma row_con (x : Col G B → ℝ) (v : V) (U : Finset V) (hv : rk v ≠ 0) (hU : U ⊆ X B v) :
    ∑ c, (mat G B rk par (Sum.inl (v, U)) c : ℝ) * x c =
      ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), ext x v S -
        ∑ S ∈ univ.filter (fun S => S ∩ X B v = U), ext x (par v) S := by
  classical
  rw [Fintype.sum_sum_type]
  have h2 : ∑ w : V, (mat G B rk par (Sum.inl (v, U)) (Sum.inr w) : ℝ) * x (Sum.inr w) = 0 :=
    Finset.sum_eq_zero fun w _ => by simp [mat]
  have h1 := sum_ext x fun w S => if S ∩ X B v = U then
      ((if w = v then (1 : ℝ) else 0) - if w = par v then 1 else 0) else 0
  rw [h2, add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h1.trans ?_)
  · simp only [mat, hv, hU, ne_eq, not_false_eq_true, true_and]
    push_cast; rfl
  · rw [Finset.sum_comm, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : S ∩ X B v = U
    · simp [h, sub_mul, Finset.sum_sub_distrib]
    · simp [h]

/-- The coverage row. -/
lemma row_cov (x : Col G B → ℝ) (v : V) :
    ∑ c, (mat G B rk par (Sum.inr v) c : ℝ) * x c =
      ∑ S ∈ univ.filter (fun S => v ∈ S), ext x v S - x (Sum.inr v) := by
  classical
  rw [Fintype.sum_sum_type]
  have h2 : ∑ w : V, (mat G B rk par (Sum.inr v) (Sum.inr w) : ℝ) * x (Sum.inr w) =
      - x (Sum.inr v) := by
    simp [mat]
  have h1 := sum_ext x fun w S => if w = v ∧ v ∈ S then (1 : ℝ) else 0
  rw [h2, sub_eq_add_neg]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h1.trans ?_)
  · simp only [mat]; push_cast; rfl
  · rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h : v ∈ S <;> simp [h]

lemma obj_eq (x : Col G B → ℝ) : LPBasis.obj (cost G B r) x = ∑ S, ext x r S := by
  classical
  unfold LPBasis.obj
  rw [Fintype.sum_sum_type]
  have h2 : ∑ w : V, (cost G B r (Sum.inr w) : ℝ) * x (Sum.inr w) = 0 :=
    Finset.sum_eq_zero fun w _ => by simp [cost]
  have h1 := sum_ext x fun w _ => if w = r then (1 : ℝ) else 0
  rw [h2, add_zero]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h1.trans ?_)
  · simp only [cost]; push_cast; rfl
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => by simp

/-- Feasible solutions are local weights. -/
lemma loc_of_feas {x : Col G B → ℝ} (hx : LPBasis.Feas (mat G B rk par) rhs x) :
    Loc G B rk par (ext x) := by
  refine ⟨ext_nonneg hx.1, fun v S h => ?_, fun v hv U hU => ?_, fun v => ?_⟩
  · by_contra hn; exact h (by rw [ext, dite_eq_right hn])
  · have h := hx.2 (Sum.inl (v, U))
    rw [row_con x v U hv hU] at h
    simp only [rhs, Int.cast_zero] at h; linarith
  · have h := hx.2 (Sum.inr v)
    rw [row_cov x v] at h
    have := hx.1 (Sum.inr v)
    simp only [rhs, Int.cast_one] at h; linarith

/-- Local weights as a solution. -/
noncomputable def sol (z : V → Finset V → ℝ) : Col G B → ℝ
  | Sum.inl c => z c.1.1 c.1.2
  | Sum.inr v => ∑ S ∈ univ.filter (fun S => v ∈ S), z v S - 1

lemma ext_sol {z : V → Finset V → ℝ} (hz : Loc G B rk par z) :
    ext (sol z : Col G B → ℝ) = z := by
  funext v S
  unfold ext
  split_ifs with h
  · rfl
  · by_contra h0; exact h (hz.supp v S (Ne.symm h0))

lemma feas_of_loc {z : V → Finset V → ℝ} (hz : Loc G B rk par z) :
    LPBasis.Feas (mat G B rk par) rhs (sol z) := by
  refine ⟨?_, ?_⟩
  · rintro (c | v)
    · exact hz.nonneg _ _
    · have := hz.cov v; show 0 ≤ _ - (1 : ℝ); linarith
  · rintro (⟨v, U⟩ | v)
    · by_cases h : rk v ≠ 0 ∧ U ⊆ X B v
      · rw [row_con _ v U h.1 h.2, ext_sol hz, hz.con v h.1 U h.2, sub_self]
        simp [rhs]
      · have : ∀ c, mat G B rk par (Sum.inl (v, U)) c = 0 := by
          rintro (c | w)
          · simp only [mat]; exact ite_eq_right fun h' => h h'.1
          · rfl
        simp [this, rhs]
    · rw [row_cov, ext_sol hz]
      show _ - (_ - (1 : ℝ)) = _
      simp [rhs]

variable {t : ℕ}

open Classical in
lemma card_fiber (hB : ∀ v, (B v).card ≤ t + 1) (v : V) :
    (univ.filter fun c : Cell G B =>
      c.1.1 = v).card ≤ 2 ^ (t + 1) := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) (hB v))
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun c => c.1.2) (fun c hc => ?_) fun c hc d hd h => ?_
  · have hc := (Finset.mem_filter.1 hc).2
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (hc ▸ c.2.1))
  · have hc := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    have hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
    exact Subtype.ext (Prod.ext (hc.trans hd.symm) h)

lemma card_col (hB : ∀ v, (B v).card ≤ t + 1) :
    Fintype.card (Col G B) ≤ (2 ^ (t + 1) + 1) * Fintype.card V := by
  classical
  have h1 : Fintype.card (Cell G B) ≤
      2 ^ (t + 1) * Fintype.card V := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun c => c.1.1)
      (t := (univ : Finset V)) (fun _ _ => Finset.mem_univ _)]
    refine (Finset.sum_le_sum fun v _ => card_fiber hB v).trans ?_
    simp [mul_comm]
  have h2 : Fintype.card (Col G B) =
      Fintype.card (Cell G B) +
        Fintype.card V := by
    rw [← Fintype.card_sum]
  rw [h2, add_mul, one_mul]; omega

lemma row_sq (hB : ∀ v, (B v).card ≤ t + 1) (i : (V × Finset V) ⊕ V) :
    ∑ c, mat G B rk par i c ^ 2 ≤ ((2 ^ (t + 2) + 1 : ℕ) : ℤ) := by
  classical
  have hf : ∀ v, ∑ c : Cell G B,
      (if c.1.1 = v then (1 : ℤ) else 0) ≤ 2 ^ (t + 1) := fun v => by
    rw [Finset.sum_boole]; exact_mod_cast card_fiber hB v
  have hp : ((2 ^ (t + 2) + 1 : ℕ) : ℤ) = 2 ^ (t + 1) + 2 ^ (t + 1) + 1 := by
    push_cast; ring
  rw [hp, Fintype.sum_sum_type]
  have hpos : (0 : ℤ) < 2 ^ (t + 1) := by positivity
  rcases i with ⟨v, U⟩ | v
  · have h2 : ∑ w : V, mat G B rk par (Sum.inl (v, U)) (Sum.inr w) ^ 2 = 0 := by simp [mat]
    have h1 := (Finset.sum_le_sum fun c (_ : c ∈ univ) =>
      show mat G B rk par (Sum.inl (v, U)) (Sum.inl c) ^ 2 ≤
        (if c.1.1 = v then (1 : ℤ) else 0) + (if c.1.1 = par v then 1 else 0) by
          simp only [mat]; split_ifs <;> norm_num)
    rw [Finset.sum_add_distrib] at h1
    have := hf v; have := hf (par v)
    linarith
  · have h2 : ∑ w : V, mat G B rk par (Sum.inr v) (Sum.inr w) ^ 2 = 1 := by simp [mat]
    have h1 := (Finset.sum_le_sum fun c (_ : c ∈ univ) =>
      show mat G B rk par (Sum.inr v) (Sum.inl c) ^ 2 ≤ (if c.1.1 = v then (1 : ℤ) else 0) by
        simp only [mat]; split_ifs <;> simp_all)
    have := hf v
    linarith

end LP

end Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : ℕ}

/-- The fractional chromatic number of the empty graph on no vertices is zero. -/
lemma fracChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    fracChromaticNumber G = 0 := by
  have h := upper_empty G
  obtain ⟨f, hf⟩ := exists_optimal G
  refine le_antisymm h ?_
  rw [← hf]; exact Finset.sum_nonneg fun I _ => f.nonneg I
where
  upper_empty (G : SimpleGraph V) : fracChromaticNumber G ≤ 0 := by
    let f : FracColoring G := ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl, fun v => isEmptyElim v⟩
    simpa [FracColoring.weight, f] using fracChromaticNumber_le f

/-- **Bounded treewidth gives small denominators.** -/
theorem treewidth_denominator (h : TreewidthLE G t) : ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧
    q ^ 2 ≤ (2 ^ (t + 2) + 1) ^ ((2 ^ (t + 1) + 1) * Fintype.card V) ∧
    fracChromaticNumber G = p / q := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 1, one_pos, by simp, by simp [fracChromaticNumber_of_isEmpty]⟩
  obtain ⟨B, rk, hE⟩ := exists_elim h
  -- the first vertex
  obtain ⟨r, -, hrmin⟩ := (univ : Finset V).exists_min_image rk Finset.univ_nonempty
  have hr : rk r = 0 := by
    rcases hE.par r (Finset.mem_univ _) with h0 | ⟨p, -, hp, -⟩
    · exact h0
    · have := hrmin p (Finset.mem_univ _); omega
  have hpar : ∀ v, ∃ p, rk v ≠ 0 → rk p < rk v ∧ Tree.X B v ⊆ B p := by
    intro v
    rcases hE.par v (Finset.mem_univ _) with h0 | ⟨p, -, h1, h2⟩
    · exact ⟨v, fun h => absurd h0 h⟩
    · exact ⟨p, fun _ => ⟨h1, h2⟩⟩
  choose par hpar using hpar
  have hB : ∀ v, (B v).card ≤ t + 1 := fun v => hE.size v (Finset.mem_univ _)
  obtain ⟨f, hf⟩ := exists_optimal G
  have hloc : Tree.Loc G B rk par (Tree.restrict B f) :=
    Tree.loc_restrict (fun v => hE.mem v (Finset.mem_univ _)) (fun v hv => (hpar v hv).2) f
  have hobj : LPBasis.obj (Tree.cost G B r) (Tree.sol (Tree.restrict B f)) =
      fracChromaticNumber G := by
    rw [Tree.obj_eq, Tree.ext_sol hloc, Tree.restrict_total, hf]
  have hopt : LPBasis.Opt (Tree.mat G B rk par) Tree.rhs (Tree.cost G B r)
      (Tree.sol (Tree.restrict B f)) := by
    refine ⟨Tree.feas_of_loc hloc, fun y hy => ?_⟩
    obtain ⟨g, hg⟩ := Tree.exists_coloring hE (Tree.loc_of_feas hy) hpar hr
    rw [hobj, Tree.obj_eq, ← hg]
    exact fracChromaticNumber_le g
  obtain ⟨p, q, hq, hbound, hpq⟩ := LPBasis.exists_denominator (K := 2 ^ (t + 2) + 1)
    (Nat.le_add_left _ _) (Tree.row_sq hB) hopt
  exact ⟨p, q, hq, hbound.trans (Nat.pow_le_pow_right (Nat.le_add_left _ _) (Tree.card_col hB)),
    hobj ▸ hpq⟩

/-- The constant `C_t = (2^(t+1) + 1) log(2^(t+2) + 1) / 2`. -/
noncomputable def treewidthConstant (t : ℕ) : ℝ :=
  (2 ^ (t + 1) + 1) * Real.log (2 ^ (t + 2) + 1) / 2

lemma le_exp_of_sq {q N : ℕ} (h : q ^ 2 ≤ (2 ^ (t + 2) + 1) ^ ((2 ^ (t + 1) + 1) * N)) :
    (q : ℝ) ≤ Real.exp (treewidthConstant t * N) := by
  have h1 : (q : ℝ) ^ 2 ≤ (2 ^ (t + 2) + 1) ^ ((2 ^ (t + 1) + 1) * N) := by exact_mod_cast h
  have h2 : Real.exp (treewidthConstant t * N) ^ 2 =
      (2 ^ (t + 2) + 1) ^ ((2 ^ (t + 1) + 1) * N) := by
    have hpos : (0 : ℝ) < 2 ^ (t + 2) + 1 := by positivity
    conv_rhs => rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
    rw [← Real.exp_nat_mul]
    congr 1
    unfold treewidthConstant
    push_cast; ring
  rw [← h2] at h1
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h1

/-- **Denominators grow at most exponentially on graphs of bounded treewidth.**  Every reduced
fraction `p / q` equal to `χ_f(G)` has `q ≤ exp (C_t N)`. -/
theorem treewidth_bound (h : TreewidthLE G t) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : IsCoprime p (q : ℤ)) (hpq : fracChromaticNumber G = p / q) :
    (q : ℝ) ≤ Real.exp (treewidthConstant t * Fintype.card V) := by
  obtain ⟨a, b, hb, hbound, hab⟩ := treewidth_denominator h
  refine le_trans ?_ (le_exp_of_sq hbound)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have he : (p : ℝ) * b = a * q := (div_eq_div_iff hq' hb').1 (hpq.symm.trans hab)
  have he' : p * (b : ℤ) = a * q := by exact_mod_cast he
  have hdvd : (q : ℤ) ∣ b := hcop.symm.dvd_of_dvd_mul_left (he' ▸ Dvd.intro_left a rfl)
  exact_mod_cast Nat.le_of_dvd hb (Int.natCast_dvd_natCast.1 hdvd)

/-- **Positive one-edge increases are at least exponentially small.** -/
theorem treewidth_increase (h : TreewidthLE G t) (x y : V)
    (hlt : fracChromaticNumber G < fracChromaticNumber (G ⊔ SimpleGraph.edge x y)) :
    Real.exp (-((treewidthConstant t + treewidthConstant (t + 1)) * Fintype.card V)) ≤
      fracChromaticNumber (G ⊔ SimpleGraph.edge x y) - fracChromaticNumber G := by
  obtain ⟨a, b, hb, hbb, hab⟩ := treewidth_denominator h
  obtain ⟨c, d, hd, hdb, hcd⟩ := treewidth_denominator (h.sup_edge x y)
  have h1 := le_exp_of_sq hbb
  have h2 := le_exp_of_sq hdb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiff : fracChromaticNumber (G ⊔ SimpleGraph.edge x y) - fracChromaticNumber G =
      ((c * b - a * d : ℤ) : ℝ) / (b * d) := by
    rw [hab, hcd]; push_cast; field_simp
  have hpos : (1 : ℝ) ≤ ((c * b - a * d : ℤ) : ℝ) := by
    have : (0 : ℝ) < ((c * b - a * d : ℤ) : ℝ) := by
      have h3 : 0 < ((c * b - a * d : ℤ) : ℝ) / (b * d) := hdiff ▸ sub_pos.2 hlt
      exact (div_pos_iff_of_pos_right (mul_pos hb' hd')).1 h3
    have h4 : (0 : ℤ) < c * b - a * d := by exact_mod_cast this
    exact_mod_cast h4
  rw [hdiff, Real.exp_neg, inv_eq_one_div]
  refine div_le_div₀ (by linarith) hpos (mul_pos hb' hd') ?_
  rw [add_mul, Real.exp_add]
  exact mul_le_mul h1 h2 hd'.le (Real.exp_pos _).le

end FracDenom
