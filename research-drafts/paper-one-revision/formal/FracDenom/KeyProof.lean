/-
Proof of `KeyTableSystem`.

* The Walsh identity is transported to Boolean addresses (`Wr_mul_Wr`, `walsh_double'`).
* Quota algebra (`forced`): in every distribution on satisfying assignments of the Walsh
  circuit's CNF that meets the quotas (`2/4` on both outputs of every row, `1/4` on the
  terminal symbol), the observed symbol `X_{a0}` has probability exactly `1 / (4 r^r)`.
  Each row is the row device of `RowDevice.lean` (`row_eq`): equal quotas on its two
  outputs force `P(pos) = P(neg)`; these are the equations `y = W x` and `W y = x ∘ next`
  and the two halving rows, the rows of a symbolic count program over the trial's symbol.
* Existence (`trials_exist`): symbol probabilities `x_{enum k} = r^k / (4 r^r)`,
  `y = W x` split by sign, terminal `1/4`, dummy for the rest, and independent uniform
  free bits.  Because the algebra already forces the observed probability, the
  existence direction only has to meet the quotas.
-/
import FracDenom.Circuit
import FracDenom.RowDevice
import FracDenom.Walsh
import FracDenom.Split

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.WalshCircuit

open Signal (Sat3)

variable {h : ℕ}

/-! ### The Walsh matrix on Boolean addresses -/

/-- Number of common ones. -/
def cntA (i j : A h) : ℕ := ∑ k, if i k && j k then 1 else 0

/-- The Walsh sign `(-1)^(i · j)`. -/
def Wr (i j : A h) : ℝ := if (cntA i j).bodd then -1 else 1

lemma neg_one_pow_bodd (n : ℕ) : ((-1 : ℤ) ^ n) = if n.bodd then -1 else 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.bodd_succ]; cases n.bodd <;> simp

/-- Boolean addresses as `ZMod 2` addresses. -/
def eqZ : A h ≃ Walsh.Addr h where
  toFun i k := if i k then 1 else 0
  invFun a k := decide (a k = 1)
  left_inv i := by funext k; cases hk : i k <;> simp [hk]
  right_inv a := by
    funext k
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (a k) with hz | hz <;> simp [hz]

lemma W_eqZ (i j : A h) : (Walsh.W (eqZ i) (eqZ j) : ℝ) = Wr i j := by
  have : ∑ k, (eqZ i k * eqZ j k).val = cntA i j := by
    unfold cntA
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eqZ, Equiv.coe_fn_mk]
    cases i k <;> cases j k <;> rfl
  unfold Walsh.W Wr
  rw [this, neg_one_pow_bodd]
  split_ifs <;> simp

lemma Wr_mul_Wr (i l : A h) : ∑ j, Wr i j * Wr j l = if i = l then (2 ^ h : ℝ) else 0 := by
  have hW := Walsh.W_mul_W (eqZ i) (eqZ l)
  have h2 : ∑ j, Wr i j * Wr j l =
      ((∑ a, Walsh.W (eqZ i) a * Walsh.W a (eqZ l) : ℤ) : ℝ) := by
    push_cast
    rw [← Equiv.sum_comp eqZ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [W_eqZ, W_eqZ]
  rw [h2, hW]
  by_cases hil : i = l
  · simp [hil]
  · have : eqZ i ≠ eqZ l := fun h' => hil (eqZ.injective h')
    simp [hil, this]

/-- Two applications of the Walsh system multiply by `r = 2^h`. -/
theorem walsh_double' {x y z : A h → ℝ} (hy : ∀ i, y i = ∑ j, Wr i j * x j)
    (hz : ∀ i, z i = ∑ j, Wr i j * y j) (i : A h) : z i = 2 ^ h * x i := by
  rw [hz]
  simp_rw [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ l, ∑ j, Wr i j * (Wr j l * x l) = (if i = l then (2 ^ h : ℝ) else 0) * x l := by
    intro l
    simp_rw [← mul_assoc, ← Finset.sum_mul, Wr_mul_Wr]
  simp_rw [this]
  simp

lemma Wr_sum (i a : A h) (b : Bool) :
    ∑ j, Wr i j * ind (b && decide (a = j)) = Wr i a * ind b := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj; simp [ind, Ne.symm hj]
  · simp

/-! ### Boolean identities for one row -/

lemma ind_or {a b : Bool} (hab : (a && b) = false) : ind (a || b) = ind a + ind b := by
  cases a <;> cases b <;> simp_all [ind]


/-! ### Facts about the intended values -/

variable (τ : WV h → Bool)

lemma D_eq (i : A h) : D τ i = decide (adr τ = i) := by
  unfold D decV leaf
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, funext_iff]
  rfl

lemma Q_eq (i : A h) : Q τ i = (cntA i (adr τ)).bodd := rfl

lemma Wr_adr (i : A h) : Wr i (adr τ) = if Q τ i then -1 else 1 := rfl

/-- Positive part of row `i` of `y = W x`. -/
def pos1 (i : A h) : Bool := (tYp τ && D τ i) || (tX τ && Q τ i)
/-- Negative part of row `i` of `y = W x`. -/
def neg1 (i : A h) : Bool := (tYm τ && D τ i) || (tX τ && !Q τ i)
/-- Positive part of row `i` of `W y = x ∘ next`. -/
noncomputable def pos2 (i : A h) : Bool := (tYp τ && !Q τ i) || (tYm τ && Q τ i)
/-- Negative part of row `i` of `W y = x ∘ next`. -/
noncomputable def neg2 (i : A h) : Bool := ((tYp τ && Q τ i) || (tYm τ && !Q τ i)) || NV τ i

lemma excl1 (i : A h) : (pos1 τ i && neg1 τ i) = false := by
  unfold pos1 neg1 tYp tYm tN12 tX
  cases τ (.tag 0) <;> cases τ (.tag 1) <;> cases τ (.tag 2) <;> cases D τ i <;> cases Q τ i <;> rfl

lemma excl2 (i : A h) : (pos2 τ i && neg2 τ i) = false := by
  unfold pos2 neg2 NV tFin tTerm tN123 tYm tYp tN12 tX
  split <;>
  · cases τ (.tag 0) <;> cases τ (.tag 1) <;> cases τ (.tag 2) <;> cases τ (.tag 3) <;>
      cases τ (.zbit 0) <;> cases τ (.zbit 1) <;> cases Q τ i <;> simp

lemma row1_diff (i : A h) : ind (pos1 τ i) - ind (neg1 τ i) =
    ind (tYp τ && D τ i) - ind (tYm τ && D τ i) - ∑ j, Wr i j * ind (tX τ && D τ j) := by
  have hs : ∑ j, Wr i j * ind (tX τ && D τ j) = Wr i (adr τ) * ind (tX τ) := by
    rw [← Wr_sum i (adr τ) (tX τ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_eq]
  rw [hs, Wr_adr, D_eq]
  unfold pos1 neg1 tYp tYm tN12 tX
  rw [D_eq]
  cases τ (.tag 0) <;> cases τ (.tag 1) <;> cases τ (.tag 2) <;> cases decide (adr τ = i) <;>
    cases Q τ i <;> simp [ind]

lemma row2_diff (i : A h) : ind (pos2 τ i) - ind (neg2 τ i) =
    ∑ j, Wr i j * (ind (tYp τ && D τ j) - ind (tYm τ && D τ j)) - ind (NV τ i) := by
  have : ∑ j, Wr i j * (ind (tYp τ && D τ j) - ind (tYm τ && D τ j)) =
      Wr i (adr τ) * ind (tYp τ) - Wr i (adr τ) * ind (tYm τ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, D_eq τ, Wr_sum]
  rw [this, Wr_adr]
  unfold pos2 neg2 NV tFin tTerm tN123 tYm tYp tN12 tX
  split <;>
  · cases τ (.tag 0) <;> cases τ (.tag 1) <;> cases τ (.tag 2) <;> cases τ (.tag 3) <;>
      cases τ (.zbit 0) <;> cases τ (.zbit 1) <;>
      cases Q τ i <;> simp [ind]

/-! The outputs of every row are those of the row device (`RowDevice.lean`). -/

lemma val_row1_8 (i : A h) :
    val τ (.row1 i 8) = out1 (pos1 τ i) (neg1 τ i) (τ (.free false i)) := rfl
lemma val_row1_9 (i : A h) :
    val τ (.row1 i 9) = out2 (pos1 τ i) (neg1 τ i) (τ (.free false i)) := rfl
lemma val_row2_10 (i : A h) :
    val τ (.row2 i 10) = out1 (pos2 τ i) (neg2 τ i) (τ (.free true i)) := rfl
lemma val_row2_11 (i : A h) :
    val τ (.row2 i 11) = out2 (pos2 τ i) (neg2 τ i) (τ (.free true i)) := rfl

/-! ### Quota outputs -/

/-- Quota outputs: the symbol `S`, the two outputs of every Walsh row, and the two outputs
of the two halving rows.  Every quota is `1/2`. -/
abbrev J (h : ℕ) := Option (Bool × A h × Bool) ⊕ (Fin 2 × Bool)

instance : DecidableEq (J h) := instDecidableEqSum

instance : Fintype (J h) := instFintypeSum _ _

/-- The variable of a quota output. -/
def outJ : J h → WV h
  | Sum.inl none => .sym 4
  | Sum.inl (some (false, i, b)) => .row1 i (if b then 9 else 8)
  | Sum.inl (some (true, i, b)) => .row2 i (if b then 11 else 10)
  | Sum.inr (k, b) => .row3 k (if b then 5 else 4)

/-- Quotas out of four (all `2/4 = 1/2`). -/
def hqJ : J h → ℕ := fun _ => 2

lemma hqJ_le (j : J h) : hqJ j ≤ 4 := by simp [hqJ]

lemma hqJ_div (j : J h) : (hqJ j : ℝ) / 4 = 1 / 2 := by simp [hqJ]; norm_num

lemma val_row3_4 (k : Fin 2) :
    val τ (.row3 k 4) = out1 (row3V τ k 0) (row3V τ k 1) (τ (.zfree k)) := rfl
lemma val_row3_5 (k : Fin 2) :
    val τ (.row3 k 5) = out2 (row3V τ k 0) (row3V τ k 1) (τ (.zfree k)) := rfl

lemma excl3 (k : Fin 2) : (row3V τ k 0 && row3V τ k 1) = false := by
  simp only [row3V]; cases tSrc τ k <;> cases τ (.zbit k) <;> rfl

lemma src_split (k : Fin 2) : ind (tSrc τ k) = ind (row3V τ k 0) + ind (row3V τ k 1) := by
  simp only [row3V]; cases tSrc τ k <;> cases τ (.zbit k) <;> simp [ind]

lemma tSrc_zero : tSrc τ 0 = tTerm τ := rfl
lemma tSrc_one : tSrc τ 1 = row3V τ 0 0 := rfl
lemma tFin_eq : tFin τ = row3V τ 1 0 := rfl

/-! ### The forcing algebra -/

section Forced

variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → WV h → Bool)

/-- Expectation. -/
def Ex (f : (WV h → Bool) → ℝ) : ℝ := ∑ ω, p ω * f (σ ω)

lemma Ex_sub (f g : (WV h → Bool) → ℝ) : Ex p σ (fun τ => f τ - g τ) = Ex p σ f - Ex p σ g := by
  simp [Ex, mul_sub, Finset.sum_sub_distrib]

lemma Ex_wsum (c : A h → ℝ) (f : A h → (WV h → Bool) → ℝ) :
    Ex p σ (fun τ => ∑ j, c j * f j τ) = ∑ j, c j * Ex p σ (f j) := by
  simp only [Ex, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring

lemma Ex_congr {f g : (WV h → Bool) → ℝ} (hfg : ∀ ω, p ω ≠ 0 → f (σ ω) = g (σ ω)) :
    Ex p σ f = Ex p σ g := by
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : p ω = 0
  · simp [h0]
  · rw [hfg ω h0]

lemma enum_symm_enum (k : Fin (2 ^ h)) : (enum (h := h)).symm (enum k) = k := by simp

lemma nxt_enum (k : ℕ) (hk : k + 1 < 2 ^ h) :
    nxt (enum (h := h) ⟨k, by omega⟩) = some (enum ⟨k + 1, hk⟩) := by
  simp [nxt, hk]

lemma nxt_last : nxt (enum (h := h) ⟨2 ^ h - 1, by have := Nat.two_pow_pos h; omega⟩) = none := by
  have := Nat.two_pow_pos h
  simp only [nxt, Equiv.symm_apply_apply]
  rw [dite_eq_right]; omega

/-- **Forcing.**  Meeting all quotas (each `1/2`) forces the observed symbol to have
probability `1 / (8 r^r)`. -/
theorem forced (hval : ∀ ω, p ω ≠ 0 → σ ω = val (σ ω))
    (hquota : ∀ j, ∑ ω, p ω * ind (σ ω (outJ j)) = 1 / 2) :
    Ex p σ (fun τ => ind (τ .obs)) = 1 / (8 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
  -- read everything through the intended values
  have hv : ∀ (v : WV h), Ex p σ (fun τ => ind (τ v)) = Ex p σ (fun τ => ind (val τ v)) :=
    fun v => Ex_congr p σ fun ω hω => by
      exact congrArg (fun τ => ind (τ v)) (hval ω hω)
  set x : A h → ℝ := fun j => Ex p σ (fun τ => ind (tX τ && D τ j))
  set y : A h → ℝ := fun j => Ex p σ (fun τ => ind (tYp τ && D τ j) - ind (tYm τ && D τ j))
  -- rows of `y = W x`
  have hy : ∀ i, y i = ∑ j, Wr i j * x j := by
    intro i
    have q1 := hquota (Sum.inl (some (false, i, false)))
    have q2 := hquota (Sum.inl (some (false, i, true)))
    simp only [outJ, Bool.false_eq_true, ite_false, ite_true] at q1 q2
    change Ex p σ (fun τ => ind (τ (.row1 i 8))) = _ at q1
    change Ex p σ (fun τ => ind (τ (.row1 i 9))) = _ at q2
    rw [hv] at q1 q2
    simp only [val_row1_8, val_row1_9] at q1 q2
    have hd : Ex p σ (fun τ => ind (pos1 τ i) - ind (neg1 τ i)) = 0 := by
      rw [Ex_sub, sub_eq_zero]
      simp only [Ex] at q1 q2 ⊢
      exact row_eq p _ _ (fun ω => σ ω (.free false i)) (q1.trans q2.symm)
    simp_rw [row1_diff] at hd
    rw [Ex_sub, Ex_sub, Ex_wsum] at hd
    simp only [y, Ex_sub]
    linarith
  -- rows of `W y = x ∘ next`
  have hz : ∀ i, Ex p σ (fun τ => ind (NV τ i)) = ∑ j, Wr i j * y j := by
    intro i
    have q1 := hquota (Sum.inl (some (true, i, false)))
    have q2 := hquota (Sum.inl (some (true, i, true)))
    simp only [outJ, Bool.false_eq_true, ite_false, ite_true] at q1 q2
    change Ex p σ (fun τ => ind (τ (.row2 i 10))) = _ at q1
    change Ex p σ (fun τ => ind (τ (.row2 i 11))) = _ at q2
    rw [hv] at q1 q2
    simp only [val_row2_10, val_row2_11] at q1 q2
    have hd : Ex p σ (fun τ => ind (pos2 τ i) - ind (neg2 τ i)) = 0 := by
      rw [Ex_sub, sub_eq_zero]
      simp only [Ex] at q1 q2 ⊢
      exact row_eq p _ _ (fun ω => σ ω (.free true i)) (q1.trans q2.symm)
    simp_rw [row2_diff] at hd
    rw [Ex_sub, Ex_wsum] at hd
    linarith
  have hdouble := walsh_double' hy hz
  -- the chain
  have hS : Ex p σ (fun τ => ind (tTerm τ)) = 1 / 2 := by
    have := hquota (Sum.inl none)
    simp only [outJ] at this
    change Ex p σ (fun τ => ind (τ (.sym 4))) = _ at this
    rw [hv] at this
    simpa [val] using this
  -- the halving rows
  have hhalf : ∀ k : Fin 2,
      Ex p σ (fun τ => ind (row3V τ k 0)) = Ex p σ (fun τ => ind (row3V τ k 1)) := by
    intro k
    have q1 := hquota (Sum.inr (k, false))
    have q2 := hquota (Sum.inr (k, true))
    simp only [outJ, Bool.false_eq_true, ite_false, ite_true] at q1 q2
    change Ex p σ (fun τ => ind (τ (.row3 k 4))) = _ at q1
    change Ex p σ (fun τ => ind (τ (.row3 k 5))) = _ at q2
    rw [hv] at q1 q2
    simp only [val_row3_4, val_row3_5] at q1 q2
    simp only [Ex] at q1 q2 ⊢
    exact row_eq p _ _ (fun ω => σ ω (.zfree k)) (q1.trans q2.symm)
  have hsplit : ∀ k : Fin 2, Ex p σ (fun τ => ind (tSrc τ k)) =
      Ex p σ (fun τ => ind (row3V τ k 0)) + Ex p σ (fun τ => ind (row3V τ k 1)) := by
    intro k
    unfold Ex
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    beta_reduce; rw [src_split]; ring
  have hterm : Ex p σ (fun τ => ind (tFin τ)) = 1 / 8 := by
    have h0 := hsplit 0
    have h1 := hsplit 1
    have e0 := hhalf 0
    have e1 := hhalf 1
    simp only [tSrc_zero] at h0
    simp only [tSrc_one] at h1
    simp only [tFin_eq]
    linarith
  have hchain : ∀ k (hk : k < 2 ^ h),
      x (enum ⟨k, hk⟩) = (2 ^ h : ℝ) ^ k * x (enum ⟨0, Nat.two_pow_pos h⟩) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have e := hdouble (enum ⟨k, by omega⟩)
      simp only [NV, nxt_enum k hk] at e
      rw [pow_succ, mul_comm _ (2 ^ h : ℝ), mul_assoc, ← ih (by omega)]
      exact e
  have hlast := hdouble (enum ⟨2 ^ h - 1, by have := Nat.two_pow_pos h; omega⟩)
  simp only [NV, nxt_last] at hlast
  rw [hterm, hchain _ _] at hlast
  have hobs : Ex p σ (fun τ => ind (τ .obs)) = x (enum ⟨0, Nat.two_pow_pos h⟩) := by
    rw [hv]; rfl
  rw [hobs]
  have hr : (2 : ℝ) ^ h * (2 ^ h) ^ (2 ^ h - 1) = (2 ^ h) ^ (2 ^ h) := by
    rw [← pow_succ']; congr 1; have := Nat.two_pow_pos h; omega
  rw [← mul_assoc, hr] at hlast
  push_cast
  have hpos : (0 : ℝ) < (2 ^ h) ^ (2 ^ h) := by positivity
  field_simp
  linarith

end Forced

/-! ### Existence of quota-feasible trials -/

section Exist

/-- The tag bits of the seven symbol kinds `X, Y⁺, Y⁻, S₁₁, S₁₀, S₀, dummy`. -/
def tagBits : Fin 7 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, false, false], ![false, false, true, false],
    ![false, false, false, true], ![false, false, false, true], ![false, false, false, true],
    ![false, false, false, false]]

/-- The halving bits `z₀, z₁` of the seven kinds. -/
def zBits : Fin 7 → Fin 2 → Bool :=
  ![![false, false], ![false, false], ![false, false], ![true, true], ![true, false],
    ![false, false], ![false, false]]

/-- Indices of the free bits: one per Walsh row and one per halving row. -/
abbrev FreeIdx (h : ℕ) := (Bool × A h) ⊕ Fin 2

/-- Trials: a symbol (a kind and an address) and the free bits. -/
abbrev Ωt (h : ℕ) := (Fin 7 × A h) × (FreeIdx h → Bool)

/-- The input assignment of a trial. -/
def τω (ω : Ωt h) : WV h → Bool
  | .tag k => tagBits ω.1.1 k
  | .bit k => ω.1.2 k
  | .free b i => ω.2 (Sum.inl (b, i))
  | .zbit k => zBits ω.1.1 k
  | .zfree k => ω.2 (Sum.inr k)
  | _ => false

/-- The input assignment without free bits. -/
def τ0 (κ : Fin 7) (a : A h) : WV h → Bool := τω ((κ, a), fun _ => false)

lemma tX_τ0 (κ : Fin 7) (a : A h) : tX (τ0 κ a) = decide (κ = 0) := by fin_cases κ <;> rfl
lemma tYp_τ0 (κ : Fin 7) (a : A h) : tYp (τ0 κ a) = decide (κ = 1) := by fin_cases κ <;> rfl
lemma tYm_τ0 (κ : Fin 7) (a : A h) : tYm (τ0 κ a) = decide (κ = 2) := by fin_cases κ <;> rfl
lemma tTerm_τ0 (κ : Fin 7) (a : A h) :
    tTerm (τ0 κ a) = (decide (κ = 3) || decide (κ = 4) || decide (κ = 5)) := by
  fin_cases κ <;> rfl
lemma tFin_τ0 (κ : Fin 7) (a : A h) : tFin (τ0 κ a) = decide (κ = 3) := by fin_cases κ <;> rfl
lemma r00_τ0 (κ : Fin 7) (a : A h) :
    row3V (τ0 κ a) 0 0 = (decide (κ = 3) || decide (κ = 4)) := by fin_cases κ <;> rfl
lemma r01_τ0 (κ : Fin 7) (a : A h) : row3V (τ0 κ a) 0 1 = decide (κ = 5) := by
  fin_cases κ <;> rfl
lemma r10_τ0 (κ : Fin 7) (a : A h) : row3V (τ0 κ a) 1 0 = decide (κ = 3) := by
  fin_cases κ <;> rfl
lemma r11_τ0 (κ : Fin 7) (a : A h) : row3V (τ0 κ a) 1 1 = decide (κ = 4) := by
  fin_cases κ <;> rfl
lemma adr_τ0 (κ : Fin 7) (a : A h) : adr (τ0 κ a) = a := rfl

lemma pos1_τω (ω : Ωt h) (i : A h) : pos1 (τω ω) i = pos1 (τ0 ω.1.1 ω.1.2) i := rfl
lemma neg1_τω (ω : Ωt h) (i : A h) : neg1 (τω ω) i = neg1 (τ0 ω.1.1 ω.1.2) i := rfl
lemma pos2_τω (ω : Ωt h) (i : A h) : pos2 (τω ω) i = pos2 (τ0 ω.1.1 ω.1.2) i := rfl
lemma neg2_τω (ω : Ωt h) (i : A h) : neg2 (τω ω) i = neg2 (τ0 ω.1.1 ω.1.2) i := rfl
lemma tTerm_τω (ω : Ωt h) : tTerm (τω ω) = tTerm (τ0 ω.1.1 ω.1.2) := rfl
variable (μ : Fin 7 → A h → ℝ)

lemma sum_kind (f : A h → ℝ) (c : Fin 7) :
    ∑ κ, ∑ a, μ κ a * (ind (decide (κ = c)) * f a) = ∑ a, μ c a * f a := by
  rw [Finset.sum_eq_single c]
  · simp [ind]
  · intro κ _ hκ; simp [ind, hκ]
  · simp

lemma ind_and (b c : Bool) : ind (b && c) = ind b * ind c := by
  cases b <;> cases c <;> simp [ind]

lemma Wr_ind (i a : A h) : ∑ j, Wr i j * ind (decide (a = j)) = Wr i a := by
  rw [Finset.sum_eq_single a]
  · simp [ind]
  · intro j _ hj; simp [ind, Ne.symm hj]
  · simp

lemma max_sub_max (y : ℝ) : max y 0 - max (-y) 0 = y := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hy, max_eq_right (by linarith)]; ring

lemma max_add_max (y : ℝ) : max y 0 + max (-y) 0 = |y| := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, max_eq_left (by linarith), abs_of_nonpos hy]; ring
  · rw [max_eq_left hy, max_eq_right (by linarith), abs_of_nonneg hy]; ring

/-! The explicit symbol distribution. -/

/-- `r^r`. -/
noncomputable def Rr (h : ℕ) : ℝ := ((2 : ℝ) ^ h) ^ (2 ^ h)

lemma Rr_pos : 0 < Rr h := by unfold Rr; positivity

/-- `x_{enum k} = r^k / (8 r^r)`. -/
noncomputable def xv (j : A h) : ℝ := ((2 : ℝ) ^ h) ^ ((enum.symm j).val) / (8 * Rr h)

/-- `y = W x`. -/
noncomputable def yv (i : A h) : ℝ := ∑ j, Wr i j * xv j

/-- The mass of all non-dummy symbols. -/
noncomputable def rest (h : ℕ) : ℝ := ∑ j : A h, (xv j + |yv j|) + 1 / 2

/-- The symbol distribution: `X, Y⁺, Y⁻` from the Walsh system, `S₁₁ = S₁₀ = 1/8`,
`S₀ = 1/4`, and dummy for the rest. -/
noncomputable def μv (κ : Fin 7) (a : A h) : ℝ :=
  ![xv a, max (yv a) 0, max (-yv a) 0, if a = a0 then 1 / 8 else 0,
    if a = a0 then 1 / 8 else 0, if a = a0 then 1 / 4 else 0,
    if a = a0 then 1 - rest h else 0] κ

lemma μv0 (a : A h) : μv 0 a = xv a := rfl
lemma μv1 (a : A h) : μv 1 a = max (yv a) 0 := rfl
lemma μv2 (a : A h) : μv 2 a = max (-yv a) 0 := rfl
lemma μv3 (a : A h) : μv 3 a = if a = a0 then 1 / 8 else 0 := rfl
lemma μv4 (a : A h) : μv 4 a = if a = a0 then 1 / 8 else 0 := rfl
lemma μv5 (a : A h) : μv 5 a = if a = a0 then 1 / 4 else 0 := rfl
lemma μv6 (a : A h) : μv 6 a = if a = a0 then 1 - rest h else 0 := rfl

lemma τω_free (ω : Ωt h) (b : Bool) (i : A h) : τω ω (.free b i) = ω.2 (Sum.inl (b, i)) := rfl
lemma τω_zfree (ω : Ωt h) (k : Fin 2) : τω ω (.zfree k) = ω.2 (Sum.inr k) := rfl

lemma xv_nonneg (j : A h) : 0 ≤ xv j := by
  unfold xv; have := Rr_pos (h := h); positivity

lemma xv_enum (k : Fin (2 ^ h)) : xv (enum k) = ((2 : ℝ) ^ h) ^ k.val / (8 * Rr h) := by
  simp [xv]

lemma Wr_abs (i j : A h) : |Wr i j| = 1 := by unfold Wr; split_ifs <;> simp

lemma geom_bound (n : ℕ) (hn : 1 ≤ n) :
    (1 + (n : ℝ)) * ∑ k ∈ range n, (n : ℝ) ^ k ≤ 3 * (n : ℝ) ^ n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · norm_num
  · have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hne : (n : ℝ) ≠ 1 := by linarith
    rw [geom_sum_eq hne]
    have hpos : (0 : ℝ) < n - 1 := by linarith
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ n := one_le_pow₀ (by linarith)
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith

lemma sum_xv : ∑ j : A h, xv j = (∑ k ∈ range (2 ^ h), ((2 : ℝ) ^ h) ^ k) / (8 * Rr h) := by
  rw [← Equiv.sum_comp enum]
  simp_rw [xv_enum]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => ((2 : ℝ) ^ h) ^ k)]

lemma rest_le : rest h ≤ 1 := by
  have hR := Rr_pos (h := h)
  have hy : ∀ i : A h, |yv i| ≤ ∑ j, xv j := fun i => by
    unfold yv
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, Wr_abs, one_mul, abs_of_nonneg (xv_nonneg j)]
  have hsum : ∑ j : A h, (xv j + |yv j|) ≤ (1 + (2 : ℝ) ^ h) * ∑ j : A h, xv j := by
    rw [Finset.sum_add_distrib]
    have := Finset.sum_le_sum (s := (univ : Finset (A h))) (fun i _ => hy i)
    rw [Finset.sum_const, Finset.card_univ] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have hg := geom_bound (2 ^ h) Nat.one_le_two_pow
  push_cast at hg
  have hxs : (1 + (2 : ℝ) ^ h) * ∑ j : A h, xv j ≤ 3 / 8 := by
    rw [sum_xv, mul_div_assoc', div_le_iff₀ (by positivity)]
    unfold Rr; linarith
  unfold rest; linarith

lemma μv_nonneg (κ : Fin 7) (a : A h) : 0 ≤ μv κ a := by
  have := rest_le (h := h)
  fin_cases κ
  · exact xv_nonneg a
  · exact le_max_right _ _
  · exact le_max_right _ _
  · show 0 ≤ μv 3 a; rw [μv3]; split_ifs <;> norm_num
  · show 0 ≤ μv 4 a; rw [μv4]; split_ifs <;> norm_num
  · show 0 ≤ μv 5 a; rw [μv5]; split_ifs <;> norm_num
  · show 0 ≤ μv 6 a; rw [μv6]; split_ifs <;> linarith

lemma sum_μv : ∑ κ, ∑ a : A h, μv κ a = 1 := by
  simp only [Fin.sum_univ_seven, μv0, μv1, μv2, μv3, μv4, μv5, μv6, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have : ∑ a : A h, max (yv a) 0 + ∑ a : A h, max (-yv a) 0 = ∑ a : A h, |yv a| := by
    rw [← Finset.sum_add_distrib]; simp_rw [max_add_max]
  unfold rest
  rw [Finset.sum_add_distrib]
  linarith

lemma walsh_yv (i : A h) : ∑ j, Wr i j * yv j = 2 ^ h * xv i :=
  walsh_double' (y := yv) (z := fun i => ∑ j, Wr i j * yv j) (fun _ => rfl) (fun _ => rfl) i

lemma xv_next (i i' : A h) (hi : nxt i = some i') : 2 ^ h * xv i = xv i' := by
  unfold nxt at hi
  split_ifs at hi with hk
  cases hi
  rw [xv_enum]
  unfold xv
  rw [pow_succ, mul_comm _ ((2 : ℝ) ^ h), mul_div_assoc]

lemma xv_last (i : A h) (hi : nxt i = none) : 2 ^ h * xv i = 1 / 8 := by
  unfold nxt at hi
  split_ifs at hi with hk
  have hlt := (enum.symm i).isLt
  have he : (enum.symm i).val = 2 ^ h - 1 := by omega
  have hR := Rr_pos (h := h)
  unfold xv
  rw [he, ← mul_div_assoc, ← pow_succ']
  have : 2 ^ h - 1 + 1 = 2 ^ h := by have := Nat.two_pow_pos h; omega
  rw [this]; unfold Rr; field_simp

lemma D_τ0 (κ : Fin 7) (a i : A h) : D (τ0 κ a) i = decide (a = i) := by rw [D_eq, adr_τ0]

/-- The rows of `y = W x` balance under `μv`. -/
lemma bal1 (i : A h) :
    ∑ κ, ∑ a : A h, μv κ a * (ind (pos1 (τ0 κ a) i) - ind (neg1 (τ0 κ a) i)) = 0 := by
  simp_rw [row1_diff, tX_τ0, tYp_τ0, tYm_τ0, D_τ0, ind_and, mul_sub, Finset.sum_sub_distrib]
  have e3 : ∀ κ (a : A h), μv κ a * ∑ j, Wr i j * (ind (decide (κ = 0)) * ind (decide (a = j))) =
      μv κ a * (ind (decide (κ = 0)) * Wr i a) := fun κ a => by
    rw [← Wr_ind i a]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e3, sum_kind]
  simp only [μv0, μv1, μv2]
  simp only [ind, decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [show ∑ a : A h, xv a * Wr i a = yv i by
    unfold yv; exact Finset.sum_congr rfl fun j _ => mul_comm _ _]
  rw [max_sub_max]; ring

/-- The rows of `W y = x ∘ next` balance under `μv`. -/
lemma bal2 (i : A h) :
    ∑ κ, ∑ a : A h, μv κ a * (ind (pos2 (τ0 κ a) i) - ind (neg2 (τ0 κ a) i)) = 0 := by
  simp_rw [row2_diff, tYp_τ0, tYm_τ0, D_τ0, ind_and]
  have e1 : ∀ κ (a : A h), μv κ a * (∑ j, Wr i j *
      (ind (decide (κ = 1)) * ind (decide (a = j)) - ind (decide (κ = 2)) * ind (decide (a = j))) -
        ind (NV (τ0 κ a) i)) =
      μv κ a * (ind (decide (κ = 1)) * Wr i a) - μv κ a * (ind (decide (κ = 2)) * Wr i a) -
        μv κ a * ind (NV (τ0 κ a) i) :=
    fun κ a => by
      rw [← Wr_ind i a, mul_sub, sub_left_inj]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1, Finset.sum_sub_distrib, sum_kind]
  simp only [μv1, μv2]
  have hW : ∑ a : A h, max (yv a) 0 * Wr i a - ∑ a : A h, max (-yv a) 0 * Wr i a = 2 ^ h * xv i := by
    rw [← Finset.sum_sub_distrib, ← walsh_yv]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_mul, max_sub_max, mul_comm]
  rw [hW]
  -- the right-hand side symbol
  have hN : ∑ κ, ∑ a : A h, μv κ a * ind (NV (τ0 κ a) i) = 2 ^ h * xv i := by
    unfold NV
    split
    · rename_i i' hi
      simp_rw [tX_τ0, D_τ0, ind_and, sum_kind μv (fun a => ind (decide (a = i'))) 0]
      simp only [μv0, ind, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact (xv_next i i' hi).symm
    · rename_i hi
      have := sum_kind (h := h) μv (fun _ => (1 : ℝ)) 3
      simp only [mul_one] at this
      simp_rw [tFin_τ0]
      rw [this, xv_last i hi]
      simp [μv3, Finset.sum_ite_eq']
  rw [hN]; ring

/-- The halving rows balance under `μv`. -/
lemma bal3 (k : Fin 2) :
    ∑ κ, ∑ a : A h, μv κ a * (ind (row3V (τ0 κ a) k 0) - ind (row3V (τ0 κ a) k 1)) = 0 := by
  fin_cases k
  · simp only [Fin.zero_eta, r00_τ0, r01_τ0]
    simp only [Fin.sum_univ_seven]
    simp [ind, μv3, μv4, μv5, Finset.sum_ite_eq']
    norm_num
  · simp only [Fin.mk_one, r10_τ0, r11_τ0]
    simp only [Fin.sum_univ_seven]
    simp [ind, μv3, μv4, Finset.sum_ite_eq']

/-! ### Theorem A′'s symbolic count program -/

/-- **The Walsh rows as a symbolic count program** over the symbols `(kind, address)`, one
row per free bit: the rows of `y = W x`, of `W y = x ∘ next`, and the two halving rows. -/
noncomputable def walshProg : SymProg (Fin 7 × A h) (FreeIdx h) where
  pos
    | Sum.inl (false, i) => fun s => pos1 (τ0 s.1 s.2) i
    | Sum.inl (true, i) => fun s => pos2 (τ0 s.1 s.2) i
    | Sum.inr k => fun s => row3V (τ0 s.1 s.2) k 0
  neg
    | Sum.inl (false, i) => fun s => neg1 (τ0 s.1 s.2) i
    | Sum.inl (true, i) => fun s => neg2 (τ0 s.1 s.2) i
    | Sum.inr k => fun s => row3V (τ0 s.1 s.2) k 1

/-- The symbol frequencies of the explicit distribution. -/
noncomputable def xs (s : Fin 7 × A h) : ℝ := μv s.1 s.2

lemma sum_xs (f : Fin 7 × A h → ℝ) : ∑ s, xs s * f s = ∑ κ, ∑ a, μv κ a * f (κ, a) := by
  rw [Fintype.sum_prod_type]; rfl

/-- The explicit symbol frequencies solve the program (`bal1`, `bal2`, `bal3`). -/
lemma walsh_sol : (walshProg (h := h)).Sol xs := by
  have e : ∀ (P N : Fin 7 × A h → Bool), ∑ κ, ∑ a, μv κ a * (ind (P (κ, a)) - ind (N (κ, a))) = 0 →
      ∑ s, xs s * ind (P s) = ∑ s, xs s * ind (N s) := by
    intro P N h0
    rw [sum_xs, sum_xs]
    simp only [mul_sub, Finset.sum_sub_distrib] at h0
    linarith
  rintro (⟨_ | _, i⟩ | k)
  · exact e _ _ (bal1 i)
  · exact e _ _ (bal2 i)
  · exact e _ _ (bal3 k)

lemma walsh_excl (ρ : FreeIdx h) (s : Fin 7 × A h) :
    ((walshProg (h := h)).pos ρ s && (walshProg (h := h)).neg ρ s) = false := by
  rcases ρ with ⟨_ | _, i⟩ | k
  · exact excl1 _ i
  · exact excl2 _ i
  · exact excl3 _ k

/-- **Existence of quota-feasible trials.** -/
theorem trials_exist :
    ∃ (p : Ωt h → ℝ) (σ : Ωt h → WV h → Bool),
      (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1 ∧ (∀ ω, Sat3 circuit.lit (σ ω)) ∧
      (∀ ω, σ ω = val (σ ω)) ∧ ∀ j, ∑ ω, p ω * ind (σ ω (outJ j)) = 1 / 2 := by
  have hsum : ∑ s, xs (h := h) s = 1 := by
    have := sum_xs (h := h) (fun _ => 1); simp only [mul_one] at this; rw [this, sum_μv]
  have hc := SymProg.complete (walshProg (h := h)) xs hsum walsh_sol walsh_excl
  refine ⟨SymProg.wt xs, fun ω => val (τω ω), fun ω => div_nonneg (μv_nonneg _ _) (Nat.cast_nonneg _), ?_,
    fun ω => sat_val _, fun ω => eq_val (sat_val _), fun j => ?_⟩
  · have := SymProg.sum_wt' (ι := FreeIdx h) (xs (h := h)) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hsum]
  · rcases j with (_ | ⟨_ | _, i, _ | _⟩) | ⟨k, _ | _⟩
    · -- the symbol `S`
      have := SymProg.sum_wt' (ι := FreeIdx h) (xs (h := h)) (fun s => ind (tTerm (τ0 s.1 s.2)))
      simp only [outJ]
      change ∑ ω, SymProg.wt xs ω * ind (tTerm (τω ω)) = _
      simp_rw [tTerm_τω, this, sum_xs, tTerm_τ0]
      simp only [Fin.sum_univ_seven]
      simp [ind, μv3, μv4, μv5, Finset.sum_ite_eq']
      norm_num
    · exact (hc (Sum.inl (false, i))).1
    · exact (hc (Sum.inl (false, i))).2
    · exact (hc (Sum.inl (true, i))).1
    · exact (hc (Sum.inl (true, i))).2
    · exact (hc (Sum.inr k)).1
    · exact (hc (Sum.inr k)).2

end Exist

end FracDenom.WalshCircuit
