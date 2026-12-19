/-
The linear-size program for `A x ≤ c` (see `LinearProg.lean`).

For row `r` the two sides are `∑ A⁺ x + c⁻ s + slack` and `∑ A⁻ x + c⁺ s`.
-/
import FracDenom.LinearProg

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Lin

open _root_.FracDenom.Count

section Rows

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- Outer variables: coordinates, `s` and `0`, slack digits, partial-sum digits, adder carries and
comparison carries. -/
abbrev LB (m : ℕ) (R : Type) (L : ℕ) :=
  Fin m ⊕ Bool ⊕ (R × Fin L) ⊕ (R × Bool × Fin (m + 3) × Fin L) ⊕
    (R × Bool × Fin (m + 2) × Fin (L + 1)) ⊕ (R × Bool × Fin (L + 1))

/-- Equations: adders and comparisons. -/
abbrev LG (m : ℕ) (R : Type) (L : ℕ) := (R × Bool × Fin (m + 2) × Fin L) ⊕ (R × Fin L)

variable {L : ℕ}

abbrev lx (i : Fin m) : LB m R L := Sum.inl i
abbrev lcon (b : Bool) : LB m R L := Sum.inr (Sum.inl b)
abbrev ls (r : R) (j : Fin L) : LB m R L := Sum.inr (Sum.inr (Sum.inl (r, j)))
abbrev lp (r : R) (b : Bool) (i : Fin (m + 3)) (j : Fin L) : LB m R L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, i, j))))
abbrev lq (r : R) (b : Bool) (i : Fin (m + 2)) (j : Fin (L + 1)) : LB m R L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, i, j)))))
abbrev lc (r : R) (b : Bool) (j : Fin (L + 1)) : LB m R L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, b, j)))))

/-- Positive part (`b = true`) or negative part. -/
def cp (b : Bool) (a : ℤ) : ℕ := if b then a.toNat else (-a).toNat

lemma cp_sub (a : ℤ) : (cp true a : ℤ) - cp false a = a := by simp [cp]
lemma cp_le (b : Bool) (a : ℤ) : cp b a ≤ a.natAbs := by unfold cp; split_ifs <;> omega

/-- The coefficient of term `i` on side `b`. -/
def cf (r : R) (b : Bool) (i : Fin (m + 2)) : ℕ :=
  if h : i.val < m then cp b (A r ⟨i, h⟩) else if i.val = m then cp (!b) (c r) else 0

/-- The count multiplied by it. -/
def tv (i : Fin (m + 2)) : LB m R L := if h : i.val < m then lx ⟨i, h⟩ else lcon true

/-- Digit `j` of term `i`. -/
def ld (r : R) (b : Bool) (i : Fin (m + 2)) (j : Fin L) : LB m R L :=
  if i.val = m + 1 then (if b then ls r j else lcon false)
  else if dig (cf A c r b i) j = 1 then tv i else lcon false

/-- Left sides. -/
def eL : LG m R L → Fin 4 → LB m R L
  | Sum.inl (r, b, i, j) => ![lp r b i.castSucc j, ld A c r b i j, lq r b i j.castSucc, lcon false]
  | Sum.inr (r, j) => ![lp r true (Fin.last _) j, lc r true j.castSucc, lc r false j.succ,
      lc r false j.succ]

/-- Right sides. -/
def eR : LG m R L → Fin 4 → LB m R L
  | Sum.inl (r, b, i, j) => ![lp r b i.succ j, lq r b i j.succ, lq r b i j.succ, lcon false]
  | Sum.inr (r, j) => ![lp r false (Fin.last _) j, lc r false j.castSucc, lc r true j.succ,
      lc r true j.succ]

/-- The variables fixed to zero. -/
def lZ : LB m R L → Prop
  | Sum.inr (Sum.inl b) => b = false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, i, _)))) => i.val = 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _, _, j))))) => j.val = 0 ∨ j.val = L
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, j))))) => j.val = 0 ∨ j.val = L
  | _ => False

lemma chain_sum {K : Type} [AddCommMonoid K] : ∀ {n : ℕ} (F : Fin (n + 1) → K) (T : Fin n → K),
    F 0 = 0 → (∀ i, F i.succ = F i.castSucc + T i) → F (Fin.last n) = ∑ i, T i := by
  intro n
  induction n with
  | zero => intro F T h0 _; simpa using h0
  | succ n ih =>
    intro F T h0 h
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last, h]
    congr 1
    exact ih (fun i => F i.castSucc) (fun i => T i.castSucc) h0 (fun i => h i.castSucc)

/-- `telescope` with digit positions in `Fin`. -/
lemma telescope_fin {K : Type} [CommRing K] (p d p' : Fin L → K) (q : Fin (L + 1) → K)
    (h0 : q 0 = 0) (hL : q (Fin.last L) = 0)
    (h : ∀ j : Fin L, p j + d j + q j.castSucc = p' j + 2 * q j.succ) :
    ∑ j : Fin L, 2 ^ j.val * p' j =
      ∑ j : Fin L, 2 ^ j.val * p j + ∑ j : Fin L, 2 ^ j.val * d j := by
  have := telescope (fun j => if h : j < L then p ⟨j, h⟩ else 0)
    (fun j => if h : j < L then d ⟨j, h⟩ else 0)
    (fun j => if h : j < L + 1 then q ⟨j, h⟩ else 0)
    (fun j => if h : j < L then p' ⟨j, h⟩ else 0) L (by simpa using h0)
    (by simpa [Fin.last] using hL) (fun j hj => by
      have := h ⟨j, hj⟩
      simp only [hj, show j < L + 1 by omega, show j + 1 < L + 1 by omega, dite_true]
      exact this)
  simpa [Finset.sum_range] using this

section Sound

variable {w : LB m R L → ℝ} {s : ℝ}

lemma sum_ld (h0 : w (lcon false) = 0) (r : R) (b : Bool)
    (i : Fin (m + 2)) (hi : i.val ≠ m + 1) (hb : cf A c r b i < 2 ^ L) :
    ∑ j : Fin L, 2 ^ j.val * w (ld A c r b i j) = cf A c r b i * w (tv i) := by
  have hd := sum_dig hb
  rw [Finset.sum_range] at hd
  have hd' : ∑ j : Fin L, (2 : ℝ) ^ j.val * (dig (cf A c r b i) j : ℝ) = cf A c r b i := by
    exact_mod_cast hd
  rw [← hd', Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hle := dig_le (cf A c r b i) j
  unfold ld
  rw [ite_eq_right hi]
  by_cases h : dig (cf A c r b i) j = 1
  · rw [ite_eq_left h, h]; push_cast; ring
  · have : dig (cf A c r b i) j = 0 := by omega
    rw [ite_eq_right h, this, h0]; push_cast; ring

/-- **Soundness** of the equations. -/
theorem rows_sound (hnn : ∀ b, 0 ≤ w b) (h1 : w (lcon true) = s) (hz : ∀ b, lZ b → w b = 0)
    (he : ∀ g, ∑ i, w (eL A c g i) = ∑ i, w (eR g i))
    (hcf : ∀ r b i, cf A c r b i < 2 ^ L) (r : R) :
    ∑ i, (A r i : ℝ) * w (lx i) ≤ c r * s := by
  have h0 : w (lcon false) = 0 := hz _ rfl
  have hside : ∀ b, ∑ j : Fin L, 2 ^ j.val * w (lp r b (Fin.last _) j) =
      ∑ i : Fin (m + 2), ∑ j : Fin L, 2 ^ j.val * w (ld A c r b i j) := by
    intro b
    refine chain_sum (fun i => ∑ j : Fin L, 2 ^ j.val * w (lp r b i j)) _ ?_ fun i => ?_
    · exact Finset.sum_eq_zero fun j _ => by rw [hz (lp r b 0 j) rfl, mul_zero]
    · refine telescope_fin _ _ _ (fun j => w (lq r b i j)) (hz _ (Or.inl rfl))
        (hz _ (Or.inr rfl)) fun j => ?_
      have := he (Sum.inl (r, b, i, j))
      simp only [eL, eR, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, h0] at this
      linarith
  have hcmp : ∑ j : Fin L, 2 ^ j.val * w (lp r false (Fin.last _) j) =
      ∑ j : Fin L, 2 ^ j.val * w (lp r true (Fin.last _) j) + ∑ j : Fin L, 2 ^ j.val * (0 : ℝ) := by
    refine telescope_fin _ _ _ (fun j => w (lc r true j) - w (lc r false j)) ?_ ?_ fun j => ?_
    · rw [hz (lc r true 0) (Or.inl rfl), hz (lc r false 0) (Or.inl rfl), sub_zero]
    · rw [hz (lc r true (Fin.last L)) (Or.inr rfl), hz (lc r false (Fin.last L)) (Or.inr rfl),
        sub_zero]
    · have := he (Sum.inr (r, j))
      simp only [eL, eR, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at this
      linarith
  have hexp : ∀ b, ∑ i : Fin (m + 2), ∑ j : Fin L, 2 ^ j.val * w (ld A c r b i j) =
      ∑ i : Fin m, (cp b (A r i) : ℝ) * w (lx i) + cp (!b) (c r) * s +
        ∑ j : Fin L, 2 ^ j.val * w (ld A c r b (Fin.last _) j) := by
    intro b
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_ld A c h0 r b _ (by simp; omega) (hcf _ _ _)]
      simp [cf, tv]
    · rw [sum_ld A c h0 r b _ (by simp) (hcf _ _ _)]
      simp [cf, tv, h1]
  have hsl : 0 ≤ ∑ j : Fin L, 2 ^ j.val * w (ld A c r true (Fin.last _) j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hnn _)
  have hsf : ∑ j : Fin L, 2 ^ j.val * w (ld A c r false (Fin.last _) j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [ld, h0]
  rw [hside, hside, hexp, hexp, hsf] at hcmp
  simp only [mul_zero, Finset.sum_const_zero, add_zero, Bool.not_true, Bool.not_false] at hcmp
  have hA : ∑ i, (A r i : ℝ) * w (lx i) = ∑ i : Fin m, (cp true (A r i) : ℝ) * w (lx i) -
      ∑ i : Fin m, (cp false (A r i) : ℝ) * w (lx i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((cp true (A r i) : ℝ)) - cp false (A r i) = A r i := by exact_mod_cast cp_sub (A r i)
    rw [← this]; ring
  have hc : (c r : ℝ) * s = cp true (c r) * s - cp false (c r) * s := by
    have : ((cp true (c r) : ℝ)) - cp false (c r) = c r := by exact_mod_cast cp_sub (c r)
    rw [← this]; ring
  rw [hA, hc]; linarith

end Sound

/-! ### Completeness -/

section Complete

/-- The bit length: partial sums stay below `2 * Mr`. -/
def len : ℕ := bitLen A c + 1

lemma cp_sum_le (r : R) (b : Bool) : ∑ i : Fin (m + 2), cf A c r b i ≤ Mr A c r := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, cf A c r b i.castSucc.castSucc = cp b (A r i) := fun i => by simp [cf]
  have h2 : cf A c r b (Fin.last m).castSucc = cp (!b) (c r) := by simp [cf]
  have h3 : cf A c r b (Fin.last (m + 1)) = 0 := by simp [cf]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, h3, add_zero]
  exact Nat.add_le_add (Finset.sum_le_sum fun i _ => cp_le _ _) (cp_le _ _)

lemma two_Mr_lt (r : R) : 2 * Mr A c r < 2 ^ len A c := by
  have := Mr_lt A c r
  unfold len; rw [pow_succ]; omega

lemma cf_lt (r : R) (b : Bool) (i : Fin (m + 2)) : cf A c r b i < 2 ^ len A c := by
  have h1 := Finset.single_le_sum (f := fun i => cf A c r b i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have h2 := cp_sum_le A c r b
  have h3 := two_Mr_lt A c r
  omega

variable (s : ℕ) (z : Fin m → ℕ)

/-- The slack of a row. -/
def sk (r : R) : ℕ := (c r * s - ∑ i, A r i * (z i : ℤ)).toNat

/-- The part of the slack in trial `t`. -/
def sl (r : R) (t : ℕ) : ℕ := min (Mr A c r) (sk A c s z r - t * Mr A c r)

/-- The count of term `i`. -/
def vl (i : Fin (m + 2)) : ℕ := if h : i.val < m then z ⟨i, h⟩ else s

/-- The summand of term `i` in trial `t`. -/
def ad (r : R) (b : Bool) (i : Fin (m + 2)) (t : ℕ) : ℕ :=
  if i.val = m + 1 then (if b then sl A c s z r t else 0)
  else if t < vl s z i then cf A c r b i else 0

/-- The partial sum before term `i` in trial `t`. -/
def pt (r : R) (b : Bool) (i : ℕ) (t : ℕ) : ℕ :=
  ∑ i' : Fin (m + 2), if i'.val < i then ad A c s z r b i' t else 0

lemma pt_succ (r : R) (b : Bool) (i : Fin (m + 2)) (t : ℕ) :
    pt A c s z r b (i.val + 1) t = pt A c s z r b i.val t + ad A c s z r b i t := by
  unfold pt
  have : ad A c s z r b i t = ∑ i' : Fin (m + 2), if i' = i then ad A c s z r b i' t else 0 := by
    simp
  rw [this, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases h1 : i'.val < i.val
  · have h2 : i' ≠ i := fun h => by subst h; omega
    simp [h1, h2, show i'.val < i.val + 1 by omega]
  · by_cases h2 : i' = i
    · subst h2; simp
    · have : ¬ i'.val < i.val + 1 := fun h => h2 (Fin.ext (by omega))
      simp [h1, h2, this]

lemma pt_le (r : R) (b : Bool) (i t : ℕ) : pt A c s z r b i t ≤ 2 * Mr A c r := by
  have h1 : pt A c s z r b i t ≤ ∑ i' : Fin (m + 2), ad A c s z r b i' t :=
    Finset.sum_le_sum fun i' _ => by split_ifs <;> simp
  have h2 : ∑ i' : Fin (m + 2), ad A c s z r b i' t ≤
      ∑ i' : Fin (m + 2), (cf A c r b i' + if i' = Fin.last (m + 1) then Mr A c r else 0) := by
    refine Finset.sum_le_sum fun i' _ => ?_
    unfold ad
    by_cases h : i'.val = m + 1
    · have : i' = Fin.last (m + 1) := Fin.ext h
      rw [ite_eq_left h, ite_eq_left this]
      have : sl A c s z r t ≤ Mr A c r := min_le_left _ _
      split_ifs <;> omega
    · rw [ite_eq_right h]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ, ite_eq_left (Finset.mem_univ _)] at h2
  have := cp_sum_le A c r b
  omega

/-- Sum over the trials. -/
abbrev tot (s : ℕ) (f : ℕ → ℕ) : ℕ := ∑ t : Fin s, f t

lemma tot_le {f : ℕ → ℕ} (h : ∀ t, f t ≤ 1) : tot s f ≤ s := by
  calc tot s f ≤ ∑ _t : Fin s, 1 := Finset.sum_le_sum fun t _ => h t
    _ = s := by simp

lemma tot_initial {a k : ℕ} (h : a ≤ s) : tot s (fun t => if t < a then k else 0) = a * k := by
  unfold tot
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (univ.filter fun t : Fin s => t.val < a) =
      (Finset.range a).attachFin (fun n hn => by have := Finset.mem_range.1 hn; omega) := by
    ext t; simp [Finset.mem_attachFin]
  rw [this, Finset.card_attachFin, Finset.card_range]

/-- The comparison carries. -/
noncomputable def cc (r : R) (j : ℕ) : ℤ :=
  Carry.carry (fun j => (tot s fun t => dig (pt A c s z r true (m + 2) t) j : ℤ) -
    (tot s fun t => dig (pt A c s z r false (m + 2) t) j : ℤ)) (len A c) j

/-- The solution. -/
noncomputable def wv : LB m R (len A c) → ℕ
  | Sum.inl i => z i
  | Sum.inr (Sum.inl b) => if b then s else 0
  | Sum.inr (Sum.inr (Sum.inl (r, j))) => tot s fun t => dig (sl A c s z r t) j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, i, j)))) => tot s fun t => dig (pt A c s z r b i t) j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, i, j))))) =>
      tot s fun t => car (pt A c s z r b i t) (ad A c s z r b i t) j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (r, b, j))))) => cp b (cc A c s z r j)

variable {s z}

lemma wv_ld (hz : ∀ i, z i ≤ s) (r : R) (b : Bool) (i : Fin (m + 2)) (j : Fin (len A c)) :
    wv A c s z (ld A c r b i j) = tot s fun t => dig (ad A c s z r b i t) j := by
  by_cases hi : i.val = m + 1
  · unfold ld ad
    simp only [ite_eq_left hi]
    cases b
    · simp [wv, dig]
    · simp [wv]
  · have hv : vl s z i ≤ s := by unfold vl; split_ifs <;> simp [hz]
    have htv : wv A c s z (tv i) = vl s z i := by
      unfold tv vl; split_ifs <;> simp [wv]
    have : ∀ t, dig (ad A c s z r b i t) j =
        if t < vl s z i then dig (cf A c r b i) j else 0 := by
      intro t; unfold ad; rw [ite_eq_right hi]; split_ifs <;> simp [dig]
    simp only [this]
    rw [tot_initial s hv]
    unfold ld; rw [ite_eq_right hi]
    have hle := dig_le (cf A c r b i) j
    by_cases h : dig (cf A c r b i) j = 1
    · rw [ite_eq_left h, htv, h, mul_one]
    · have h0 : dig (cf A c r b i) j = 0 := by omega
      rw [ite_eq_right h, h0, mul_zero]; simp [wv]

lemma tot_pt (hz : ∀ i, z i ≤ s) (r : R) (b : Bool) :
    tot s (fun t => pt A c s z r b (m + 2) t) =
      ∑ i : Fin m, z i * cp b (A r i) + s * cp (!b) (c r) +
        (if b then tot s (fun t => sl A c s z r t) else 0) := by
  have : ∀ t, pt A c s z r b (m + 2) t = ∑ i : Fin (m + 2), ad A c s z r b i t := fun t =>
    Finset.sum_congr rfl fun i _ => by rw [ite_eq_left i.isLt]
  simp only [tot, this]
  rw [Finset.sum_comm, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  congr 2
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := tot_initial (k := cp b (A r i)) s (hz i)
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ¬ (i.val = m + 1) := by omega
    simp [ad, vl, cf, h1]
  · have := tot_initial (k := cp (!b) (c r)) s (le_refl s)
    rw [← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ad, vl, cf]
  · cases b <;> simp [ad]

lemma tot_sl (hz : ∀ i, z i ≤ s) (r : R) : tot s (fun t => sl A c s z r t) = sk A c s z r := by
  have h := slack_sum (Mr A c r) (sk A c s z r) s
  unfold tot sl
  rw [h, min_eq_left]
  have h1 : |c r * s - ∑ i, A r i * (z i : ℤ)| ≤ (Mr A c r : ℤ) * s := by
    have e1 : |∑ i, A r i * (z i : ℤ)| ≤ ∑ i, |A r i| * s := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz i) (abs_nonneg _)
    have e2 : |c r * s| = |c r| * s := by rw [abs_mul, Nat.abs_cast]
    have e3 := abs_sub (c r * s) (∑ i, A r i * (z i : ℤ))
    have e4 : (Mr A c r : ℤ) * s = ∑ i, |A r i| * s + |c r| * s := by
      unfold Mr; push_cast; rw [add_mul, Finset.sum_mul]
    rw [e4]; linarith
  have h2 := (le_abs_self _).trans h1
  unfold sk
  have h3 : ((s * Mr A c r : ℕ) : ℤ) = (Mr A c r : ℤ) * s := by push_cast; ring
  omega

lemma side_eq (hz : ∀ i, z i ≤ s) (r : R) (hA : ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    tot s (fun t => pt A c s z r true (m + 2) t) =
      tot s (fun t => pt A c s z r false (m + 2) t) := by
  rw [tot_pt A c hz, tot_pt A c hz, ite_eq_left rfl, tot_sl A c hz]
  have hs : (sk A c s z r : ℤ) = c r * s - ∑ i, A r i * (z i : ℤ) := by
    unfold sk; exact Int.toNat_of_nonneg (by linarith)
  have hA' : ∑ i, A r i * (z i : ℤ) = ∑ i : Fin m, (z i : ℤ) * cp true (A r i) -
      ∑ i : Fin m, (z i : ℤ) * cp false (A r i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := cp_sub (A r i)
    conv_lhs => rw [← this]
    ring
  have hc' : c r * s = (s : ℤ) * cp true (c r) - s * cp false (c r) := by
    have := cp_sub (c r)
    conv_lhs => rw [← this]
    ring
  have : ((∑ i : Fin m, z i * cp true (A r i) + s * cp (!true) (c r) + sk A c s z r : ℕ) : ℤ) =
      ((∑ i : Fin m, z i * cp false (A r i) + s * cp (!false) (c r) + 0 : ℕ) : ℤ) := by
    push_cast
    rw [hs]
    simp only [Bool.not_true, Bool.not_false]
    linarith
  simpa using (by exact_mod_cast this :
    ∑ i : Fin m, z i * cp true (A r i) + s * cp (!true) (c r) + sk A c s z r =
      ∑ i : Fin m, z i * cp false (A r i) + s * cp (!false) (c r) + 0)

lemma cc_spec (hz : ∀ i, z i ≤ s) (r : R) (hA : ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    cc A c s z r 0 = 0 ∧ cc A c s z r (len A c) = 0 ∧
    (∀ j < len A c, cc A c s z r j + ((tot s fun t => dig (pt A c s z r true (m + 2) t) j : ℤ) -
      (tot s fun t => dig (pt A c s z r false (m + 2) t) j : ℤ)) = 2 * cc A c s z r (j + 1)) ∧
    ∀ j ≤ len A c, |cc A c s z r j| ≤ s := by
  have hb : ∀ b j, (tot s fun t => dig (pt A c s z r b (m + 2) t) j) ≤ s := fun b j =>
    tot_le s fun t => dig_le _ _
  have hval : ∀ b, ∑ j ∈ range (len A c), 2 ^ j *
      (tot s fun t => dig (pt A c s z r b (m + 2) t) j) = tot s fun t => pt A c s z r b (m + 2) t := by
    intro b
    simp only [tot, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => sum_dig ?_
    exact lt_of_le_of_lt (pt_le A c s z r b _ _) (two_Mr_lt A c r)
  have hzero : ∑ j ∈ range (len A c), (2 : ℤ) ^ j *
      ((tot s fun t => dig (pt A c s z r true (m + 2) t) j : ℤ) -
        (tot s fun t => dig (pt A c s z r false (m + 2) t) j : ℤ)) = 0 := by
    have h1 := hval true
    have h2 := hval false
    rw [side_eq A c hz r hA, ← h2] at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]; exact_mod_cast h1
  have h0 := Carry.carry_zero _ _ hzero
  refine ⟨h0, Carry.carry_top _ _, fun j hj => Carry.carry_rec _ _ _ hj, ?_⟩
  refine Carry.carry_bound _ _ _ (s : ℤ) (by positivity) (fun j _ => ?_) h0
    (fun j hj => Carry.carry_rec _ _ _ hj)
  have h1 := hb true j
  have h2 := hb false j
  rw [abs_le]
  constructor
  · have : ((tot s fun t => dig (pt A c s z r false (m + 2) t) j : ℕ) : ℤ) ≤ s := by exact_mod_cast h2
    have h3 : (0 : ℤ) ≤ ((tot s fun t => dig (pt A c s z r true (m + 2) t) j : ℕ) : ℤ) := by positivity
    linarith
  · have : ((tot s fun t => dig (pt A c s z r true (m + 2) t) j : ℕ) : ℤ) ≤ s := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ ((tot s fun t => dig (pt A c s z r false (m + 2) t) j : ℕ) : ℤ) := by positivity
    linarith

/-- **Completeness** of the equations. -/
theorem rows_complete (hz : ∀ i, z i ≤ s) (hA : ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    (∀ b, wv A c s z b ≤ s) ∧ (∀ b, lZ b → wv A c s z b = 0) ∧
      ∀ g, ∑ i, wv A c s z (eL A c g i) = ∑ i, wv A c s z (eR g i) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | b | ⟨r, j⟩ | ⟨r, b, i, j⟩ | ⟨r, b, i, j⟩ | ⟨r, b, j⟩)
    · exact hz i
    · simp only [wv]; split_ifs <;> simp
    · exact tot_le s fun t => dig_le _ _
    · exact tot_le s fun t => dig_le _ _
    · exact tot_le s fun t => car_le _ _ _
    · have h1 := (cc_spec A c hz r (hA r)).2.2.2 j (by omega)
      have h2 : (cp b (cc A c s z r j) : ℤ) ≤ |cc A c s z r j| := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast cp_le b _
      simp only [wv]
      omega
  · rintro (i | b | ⟨r, j⟩ | ⟨r, b, i, j⟩ | ⟨r, b, i, j⟩ | ⟨r, b, j⟩) h
    · exact h.elim
    · have : b = false := h
      subst this; rfl
    · exact h.elim
    · have h : i.val = 0 := h
      simp [wv, h, pt, dig]
    · rcases (h : j.val = 0 ∨ j.val = len A c) with h | h
      · simp [wv, h, car_zero]
      · simp only [wv, h]
        refine Finset.sum_eq_zero fun t _ => car_top ?_
        rw [← pt_succ]
        exact lt_of_le_of_lt (pt_le A c s z r b _ _) (two_Mr_lt A c r)
    · have hs := cc_spec A c hz r (hA r)
      rcases (h : j.val = 0 ∨ j.val = len A c) with h | h
      · simp only [wv, h, hs.1]; cases b <;> rfl
      · simp only [wv, h, hs.2.1]; cases b <;> rfl
  · rintro (⟨r, b, i, j⟩ | ⟨r, j⟩)
    · simp only [eL, eR, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [wv_ld A c hz]
      have : ∀ t, dig (pt A c s z r b i t) j + dig (ad A c s z r b i t) j +
          car (pt A c s z r b i t) (ad A c s z r b i t) j =
          dig (pt A c s z r b (i.val + 1) t) j +
            2 * car (pt A c s z r b i t) (ad A c s z r b i t) (j + 1) := fun t => by
        rw [pt_succ]; exact full_adder _ _ _
      have hsum := Finset.sum_congr (rfl : (univ : Finset (Fin s)) = univ) fun t _ => this t.val
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum] at hsum
      simp only [wv, tot, Fin.val_castSucc, Fin.val_succ]
      omega
    · have h := (cc_spec A c hz r (hA r)).2.2.1 j j.isLt
      have h1 := cp_sub (cc A c s z r j)
      have h2 := cp_sub (cc A c s z r (j + 1))
      simp only [eL, eR, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, wv, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
      have h3 : ∀ b, ((tot s fun t => dig (pt A c s z r b (m + 2) t) j : ℕ) : ℤ) =
          ∑ t : Fin s, (dig (pt A c s z r b (m + 2) t) j : ℤ) := fun b => by simp [tot]
      have h4 := h3 true
      have h5 := h3 false
      omega

end Complete

end Rows

end FracDenom.Lin
