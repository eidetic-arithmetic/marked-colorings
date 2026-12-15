/-
The polytope program with coefficients in binary.

Writing every coefficient in unary would give a program of size polynomial in the
coefficients themselves.  Here each row `∑ A r i x_i ≤ c r s` becomes, at every bit position
`j < L`, the carry equation of `Carry.lean`,

  `C_j + S_j = 2 C_{j+1}`,  `S_j = ∑ digit(A r i, j) x_i - digit(c r, j) s + v_j`,

with signed binary digits in `{-1, 0, 1}`, slack digits `v_j ∈ [0, s]` and carries
`C_j = ∑_k c⁺_{jk} - ∑_k c⁻_{jk}` split into `m + 2` pieces in `[0, s]` per sign, and
`C_0 = C_L = 0`.  Each carry equation is an equality of two lists of length `O(m)`, imposed by
the array gadget `sumEq`.  So the program has `O(|R| · L · m²)` variables, where
`L = Nat.size (∑ r, Mr A c r)` is a bit length of the data.

* `binProg_sound`: every real solution at scale `s` satisfies `A x ≤ c s`
  (the carry chain telescopes in any commutative ring);
* `binProg_complete`: every natural `z ≤ s` with `A z ≤ c s` extends to a natural solution
  (carries from `Carry.complete`, bounded by `(m + 2) s`; slack digits from splitting the
  slack into `s` pieces below `2^L` and counting their bits);
* `card_binVars`, `binProg_lengths`: the size bounds.
-/
import FracDenom.Count
import FracDenom.Carry

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Count

section Binary

variable {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (A : R → Fin m → ℤ) (c : R → ℤ)

/-- The bit length used for all coefficients and slacks. -/
def bitLen : ℕ := Nat.size (∑ r, Mr A c r)

lemma Mr_lt (r : R) : Mr A c r < 2 ^ bitLen A c := by
  have h1 : Mr A c r ≤ ∑ r, Mr A c r :=
    Finset.single_le_sum (f := fun r => Mr A c r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  exact lt_of_le_of_lt h1 (Nat.lt_size_self _)

lemma natAbs_A_lt (r : R) (i : Fin m) : (A r i).natAbs < 2 ^ bitLen A c := by
  have : (A r i).natAbs ≤ Mr A c r := by
    unfold Mr
    exact le_add_right (Finset.single_le_sum (f := fun i => (A r i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact lt_of_le_of_lt this (Mr_lt A c r)

lemma natAbs_c_lt (r : R) : (c r).natAbs < 2 ^ bitLen A c :=
  lt_of_le_of_lt (le_add_left le_rfl) (Mr_lt A c r)

/-- Base variables: coordinates, the constants `s` and `0`, slack digits, carry pieces
(row, position `0..L`, sign, piece). -/
abbrev BB (A : R → Fin m → ℤ) (c : R → ℤ) :=
  Fin m ⊕ Fin 2 ⊕ (R × Fin (bitLen A c)) ⊕ (R × Fin (bitLen A c + 1) × Bool × Fin (m + 2))

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance decBB : DecidableEq (BB A c) := instDecidableEqSum
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance finBB : Fintype (BB A c) := instFintypeSum _ _

/-- The coordinate `x_i`. -/
def bx (i : Fin m) : BB A c := Sum.inl i
/-- The constant `s`. -/
def bone : BB A c := Sum.inr (Sum.inl 0)
/-- The constant `0`. -/
def bzero : BB A c := Sum.inr (Sum.inl 1)
/-- The slack digit `v_{rj}`. -/
def bdig (r : R) (j : Fin (bitLen A c)) : BB A c := Sum.inr (Sum.inr (Sum.inl (r, j)))
/-- A carry piece: positive part if `b`, negative part otherwise. -/
def bcar (r : R) (j : Fin (bitLen A c + 1)) (b : Bool) (k : Fin (m + 2)) : BB A c :=
  Sum.inr (Sum.inr (Sum.inr (r, j, b, k)))

/-- The pieces of one sign of one carry. -/
def carL (r : R) (j : Fin (bitLen A c + 1)) (b : Bool) : List (BB A c) :=
  (List.finRange (m + 2)).map fun k => bcar A c r j b k

/-- Left side of the carry equation of row `r` at position `j`:
`∑ d⁺ x + (-dc)⁺ s + v_j + C⁺_j + 2 C⁻_{j+1} + 0`. -/
def B1 (r : R) (j : Fin (bitLen A c)) : List (BB A c) :=
  ((List.finRange m).flatMap fun i => List.replicate (Carry.digit (A r i) j).toNat (bx A c i)) ++
    List.replicate (-(Carry.digit (c r) j)).toNat (bone A c) ++ [bdig A c r j] ++
    carL A c r j.castSucc true ++ carL A c r j.succ false ++ carL A c r j.succ false ++
    [bzero A c]

/-- Right side: `∑ d⁻ x + dc⁺ s + C⁻_j + 2 C⁺_{j+1} + 0`. -/
def B2 (r : R) (j : Fin (bitLen A c)) : List (BB A c) :=
  ((List.finRange m).flatMap fun i =>
      List.replicate (-(Carry.digit (A r i) j)).toNat (bx A c i)) ++
    List.replicate (Carry.digit (c r) j).toNat (bone A c) ++
    carL A c r j.castSucc false ++ carL A c r j.succ true ++ carL A c r j.succ true ++
    [bzero A c]

/-- Length of the left side, minus one. -/
def bpl (rj : R × Fin (bitLen A c)) : ℕ := (B1 A c rj.1 rj.2).length - 1
/-- Length of the right side, minus one. -/
def bql (rj : R × Fin (bitLen A c)) : ℕ := (B2 A c rj.1 rj.2).length - 1

lemma blen1 (rj : R × Fin (bitLen A c)) : (B1 A c rj.1 rj.2).length = bpl A c rj + 1 := by
  unfold bpl; have : 0 < (B1 A c rj.1 rj.2).length := by simp [B1]
  omega

lemma blen2 (rj : R × Fin (bitLen A c)) : (B2 A c rj.1 rj.2).length = bql A c rj + 1 := by
  unfold bql; have : 0 < (B2 A c rj.1 rj.2).length := by simp [B2]
  omega

/-- All variables: base variables and the array variables of every carry equation. -/
abbrev BPV (A : R → Fin m → ℤ) (c : R → ℤ) :=
  BB A c ⊕ (Σ rj : R × Fin (bitLen A c), Fin (bpl A c rj + 1) × Fin (bql A c rj + 1) × Fin 3)

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance decBPV : DecidableEq (BPV A c) := instDecidableEqSum
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
instance finBPV : Fintype (BPV A c) := instFintypeSum _ _

/-- Embedding of the gadget of `(r, j)`. -/
def ιb (rj : R × Fin (bitLen A c)) : GV (BB A c) (bpl A c rj) (bql A c rj) → BPV A c
  | Sum.inl b => Sum.inl b
  | Sum.inr a => Sum.inr ⟨rj, a⟩

/-- The carries pinned to zero: positions `0` and `L`. -/
noncomputable def bzeros : List (BB A c) :=
  bzero A c :: (Finset.univ : Finset R).toList.flatMap fun r =>
    [true, false].flatMap fun b => carL A c r 0 b ++ carL A c r (Fin.last _) b

/-- **The polytope program in binary.** -/
noncomputable def binProg : Prog (BPV A c) :=
  Prog.join (⟨[], [], [Sum.inl (bone A c)], (bzeros A c).map Sum.inl⟩ ::
    (Finset.univ : Finset (R × Fin (bitLen A c))).toList.map fun rj =>
      (sumEq (fun k => (B1 A c rj.1 rj.2).getD k (bzero A c))
        (fun k => (B2 A c rj.1 rj.2).getD k (bzero A c))).map (ιb A c rj))

/-- The coordinate variables. -/
def bxv (i : Fin m) : BPV A c := Sum.inl (bx A c i)

/-! ### The value of both sides -/

lemma sum_carL {K : Type} [AddCommMonoid K] (w : BB A c → K) (r : R) (j : Fin (bitLen A c + 1))
    (b : Bool) : ((carL A c r j b).map w).sum = ∑ k, w (bcar A c r j b k) := by
  rw [carL, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl

lemma sum_B1 {K : Type} [AddCommMonoid K] (w : BB A c → K) (r : R) (j : Fin (bitLen A c)) :
    ((B1 A c r j).map w).sum =
      ∑ i, (Carry.digit (A r i) j).toNat • w (bx A c i) +
        (-(Carry.digit (c r) j)).toNat • w (bone A c) + w (bdig A c r j) +
        ∑ k, w (bcar A c r j.castSucc true k) + ∑ k, w (bcar A c r j.succ false k) +
        ∑ k, w (bcar A c r j.succ false k) + w (bzero A c) := by
  simp only [B1, List.map_append, List.sum_append, sum_rep, List.map_replicate,
    List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sum_carL]

lemma sum_B2 {K : Type} [AddCommMonoid K] (w : BB A c → K) (r : R) (j : Fin (bitLen A c)) :
    ((B2 A c r j).map w).sum =
      ∑ i, (-(Carry.digit (A r i) j)).toNat • w (bx A c i) +
        (Carry.digit (c r) j).toNat • w (bone A c) +
        ∑ k, w (bcar A c r j.castSucc false k) + ∑ k, w (bcar A c r j.succ true k) +
        ∑ k, w (bcar A c r j.succ true k) + w (bzero A c) := by
  simp only [B2, List.map_append, List.sum_append, sum_rep, List.map_replicate,
    List.sum_replicate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sum_carL]

lemma mem_bzeros_car (r : R) (b : Bool) (k : Fin (m + 2)) :
    bcar A c r 0 b k ∈ bzeros A c ∧ bcar A c r (Fin.last _) b k ∈ bzeros A c := by
  constructor <;>
  · refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, Finset.mem_toList.2 (Finset.mem_univ r), ?_⟩)
    cases b <;> simp [carL]

lemma toNat_sub_toNat (a : ℤ) : ((a.toNat : ℕ) : ℝ) - (((-a).toNat : ℕ) : ℝ) = (a : ℝ) := by
  have := int_toNat_sub a
  exact_mod_cast this

/-- **Soundness**: every real solution at scale `s` satisfies `A x ≤ c s`. -/
theorem binProg_sound {s : ℝ} {u : BPV A c → ℝ} (h : (binProg A c).Sol s u) (r : R) :
    ∑ i, (A r i : ℝ) * u (bxv A c i) ≤ c r * s := by
  obtain ⟨hh, hb⟩ := h
  rw [binProg, Prog.holds_join] at hh
  have h0 := hh _ (List.mem_cons_self ..)
  set w : BB A c → ℝ := fun b => u (Sum.inl b) with hw
  have hone : w (bone A c) = s := h0.2.2.1 _ (by simp)
  have hz : ∀ v ∈ bzeros A c, w v = 0 := fun v hv => h0.2.2.2 _ (List.mem_map_of_mem hv)
  have hzero : w (bzero A c) = 0 := hz _ (List.mem_cons_self ..)
  set L := bitLen A c with hL
  -- the level equations
  have hlev : ∀ j : Fin L, ((B1 A c r j).map w).sum = ((B2 A c r j).map w).sum := by
    intro j
    have hrj := hh _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(r, j), Finset.mem_toList.2
      (Finset.mem_univ _), rfl⟩))
    rw [Prog.holds_map] at hrj
    have hs := sumEq_sound hrj
    simp only [Function.comp, ιb] at hs
    rw [sum_getD (B1 A c r j) _ w (blen1 A c (r, j)),
      sum_getD (B2 A c r j) _ w (blen2 A c (r, j))] at hs
    exact hs
  let Cn : ℕ → ℝ := fun j => if hj : j < L + 1 then
    ∑ k, w (bcar A c r ⟨j, hj⟩ true k) - ∑ k, w (bcar A c r ⟨j, hj⟩ false k) else 0
  let Sn : ℕ → ℝ := fun j => if hj : j < L then
    ∑ i, (Carry.digit (A r i) j : ℝ) * w (bx A c i) - (Carry.digit (c r) j : ℝ) * s +
      w (bdig A c r ⟨j, hj⟩) else 0
  have hrec : ∀ j < L, Cn j + Sn j = 2 * Cn (j + 1) := by
    intro j hj
    have e := hlev ⟨j, hj⟩
    rw [sum_B1, sum_B2] at e
    simp only [nsmul_eq_mul, hone, hzero, add_zero] at e
    have hd : ∀ i, ((Carry.digit (A r i) j).toNat : ℝ) * w (bx A c i) -
        ((-(Carry.digit (A r i) j)).toNat : ℝ) * w (bx A c i) =
        (Carry.digit (A r i) j : ℝ) * w (bx A c i) := fun i => by
      rw [← sub_mul, toNat_sub_toNat]
    have hdc := toNat_sub_toNat (Carry.digit (c r) j)
    have hsum : ∑ i, ((Carry.digit (A r i) j).toNat : ℝ) * w (bx A c i) -
        ∑ i, ((-(Carry.digit (A r i) j)).toNat : ℝ) * w (bx A c i) =
        ∑ i, (Carry.digit (A r i) j : ℝ) * w (bx A c i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => hd i
    simp only [Cn, Sn, dite_eq_left hj, dite_eq_left (show j < L + 1 by omega),
      dite_eq_left (show j + 1 < L + 1 by omega)]
    have ec : (⟨j, hj⟩ : Fin L).castSucc = ⟨j, by omega⟩ := rfl
    have es : (⟨j, hj⟩ : Fin L).succ = ⟨j + 1, by omega⟩ := rfl
    rw [ec, es] at e
    have hdcs : ((Carry.digit (c r) j).toNat : ℝ) * s - ((-(Carry.digit (c r) j)).toNat : ℝ) * s =
        (Carry.digit (c r) j : ℝ) * s := by rw [← sub_mul, hdc]
    linarith [hsum, hdcs, e]
  have hC0 : Cn 0 = 0 := by
    simp only [Cn, dite_eq_left (show 0 < L + 1 by omega)]
    have : ∀ b k, w (bcar A c r 0 b k) = 0 := fun b k =>
      hz _ (mem_bzeros_car A c r b k).1
    simp [this]
  have hCL : Cn L = 0 := by
    simp only [Cn, dite_eq_left (show L < L + 1 by omega)]
    have : ∀ b k, w (bcar A c r ⟨L, by omega⟩ b k) = 0 := fun b k =>
      hz _ (mem_bzeros_car A c r b k).2
    simp [this]
  have htel := Carry.sound Sn Cn L hC0 hCL hrec
  -- expand the telescoped sum
  have hsplit : ∑ j ∈ range L, 2 ^ j * Sn j =
      ∑ j ∈ range L, 2 ^ j * ∑ i, (Carry.digit (A r i) j : ℝ) * w (bx A c i) -
        (∑ j ∈ range L, (2 : ℝ) ^ j * (Carry.digit (c r) j : ℝ)) * s +
        ∑ j ∈ range L, (2 : ℝ) ^ j * (if hj : j < L then w (bdig A c r ⟨j, hj⟩) else 0) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    simp only [Sn, dite_eq_left hj']; ring
  have hA := Carry.linear_eq_digits (K := ℝ) Finset.univ (A r) (fun i => w (bx A c i)) L
    (fun i _ => natAbs_A_lt A c r i)
  have hc : ∑ j ∈ range L, (2 : ℝ) ^ j * (Carry.digit (c r) j : ℝ) = c r := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (Carry.sum_digit (c r) L (natAbs_c_lt A c r))
    push_cast at this; exact this
  have hv : 0 ≤ ∑ j ∈ range L, (2 : ℝ) ^ j * (if hj : j < L then w (bdig A c r ⟨j, hj⟩) else 0) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (by
      split_ifs
      · exact (hb _).1
      · exact le_rfl)
  have : ∑ i, (A r i : ℝ) * u (bxv A c i) = ∑ i, (A r i : ℝ) * w (bx A c i) := rfl
  rw [this, hA]
  rw [hsplit, hc] at htel
  linarith

/-- Splitting a natural number `X ≤ n · cap` into `n` pieces of size at most `cap`. -/
lemma pieces_sum (cap X n : ℕ) (h : X ≤ n * cap) : ∑ k : Fin n, min cap (X - k * cap) = X := by
  rw [slack_sum, min_eq_left h]

set_option maxHeartbeats 1600000 in
/-- **Completeness**: every natural `z ≤ s` with `A z ≤ c s` extends to a natural solution. -/
theorem binProg_complete {s : ℕ} (z : Fin m → ℕ) (hz : ∀ i, z i ≤ s)
    (hA : ∀ r, ∑ i, A r i * (z i : ℤ) ≤ c r * s) :
    ∃ u : BPV A c → ℕ, (binProg A c).Sol s u ∧ ∀ i, u (bxv A c i) = z i := by
  classical
  set L := bitLen A c with hL
  set N := 2 ^ L - 1 with hN
  have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  -- the slack and its binary digits
  let σ : R → ℕ := fun r => (c r * s - ∑ i, A r i * (z i : ℤ)).toNat
  have hσ : ∀ r, (σ r : ℤ) = c r * s - ∑ i, A r i * (z i : ℤ) := fun r => by
    have := hA r; simp only [σ]; omega
  have hσM : ∀ r, σ r ≤ s * N := by
    intro r
    have h1 : ∀ i, A r i * (z i : ℤ) ≥ -((A r i).natAbs * (s : ℤ)) := by
      intro i
      have hz' : (z i : ℤ) ≤ s := by exact_mod_cast hz i
      have hz0 : (0 : ℤ) ≤ z i := by positivity
      rcases le_or_gt 0 (A r i) with ha | ha
      · have : (0 : ℤ) ≤ A r i * z i := mul_nonneg ha hz0
        have : (0 : ℤ) ≤ (A r i).natAbs * (s : ℤ) := by positivity
        linarith
      · have e : ((A r i).natAbs : ℤ) = -A r i := by omega
        rw [e]; nlinarith
    have h2 : c r * (s : ℤ) ≤ (c r).natAbs * s := by
      have : c r ≤ (c r).natAbs := Int.le_natAbs
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h3 : (σ r : ℤ) ≤ (Mr A c r * s : ℕ) := by
      rw [hσ r]; simp only [Mr, Nat.cast_mul, Nat.cast_add, Nat.cast_sum]
      rw [add_mul, Finset.sum_mul]
      have := Finset.sum_le_sum fun i (_ : i ∈ univ) => (h1 i)
      simp only [Finset.sum_neg_distrib] at this
      linarith
    have h4 : Mr A c r ≤ N := by have := Mr_lt A c r; rw [← hL] at this; omega
    have : σ r ≤ Mr A c r * s := by exact_mod_cast h3
    nlinarith
  let wp : R → Fin s → ℕ := fun r k => min N (σ r - k * N)
  have hwp : ∀ r k, wp r k < 2 ^ L := fun r k => by
    have : wp r k ≤ N := min_le_left _ _
    omega
  let v : R → ℕ → ℕ := fun r j => ∑ k : Fin s, wp r k / 2 ^ j % 2
  have hv : ∀ r j, v r j ≤ s := fun r j => by
    calc v r j ≤ ∑ _k : Fin s, 1 := Finset.sum_le_sum fun k _ => by
            have := Nat.mod_lt (wp r k / 2 ^ j) two_pos; omega
      _ = s := by simp
  have hvsum : ∀ r, ∑ j ∈ range L, 2 ^ j * v r j = σ r := fun r => by
    simp only [v, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ k : Fin s, ∑ j ∈ range L, 2 ^ j * (wp r k / 2 ^ j % 2)
        = ∑ k : Fin s, wp r k := Finset.sum_congr rfl fun k _ =>
          Carry.sum_digits L (wp r k) (hwp r k)
      _ = σ r := by rw [mul_comm] at *; exact pieces_sum N (σ r) s (by linarith [hσM r])
  -- digit sums and carries
  let S : R → ℕ → ℤ := fun r j =>
    ∑ i, Carry.digit (A r i) j * (z i : ℤ) - Carry.digit (c r) j * s + v r j
  have hSb : ∀ r j, |S r j| ≤ ((m + 2) * s : ℕ) := by
    intro r j
    have hd : ∀ i, |Carry.digit (A r i) j * (z i : ℤ)| ≤ s := fun i => by
      rw [abs_mul]
      have h1 := Carry.abs_digit_le (A r i) j
      have h2 : |(z i : ℤ)| ≤ s := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hz i
      nlinarith [abs_nonneg (Carry.digit (A r i) j), abs_nonneg (z i : ℤ)]
    have hc : |Carry.digit (c r) j * (s : ℤ)| ≤ s := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ s by positivity)]
      have := Carry.abs_digit_le (c r) j
      nlinarith [abs_nonneg (Carry.digit (c r) j)]
    have hvv : |(v r j : ℤ)| ≤ s := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hv r j
    have hsum : |∑ i, Carry.digit (A r i) j * (z i : ℤ)| ≤ m * s := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |Carry.digit (A r i) j * (z i : ℤ)| ≤ ∑ _i : Fin m, (s : ℤ) :=
            Finset.sum_le_sum fun i _ => hd i
        _ = m * s := by simp
    push_cast
    calc |S r j| ≤ |∑ i, Carry.digit (A r i) j * (z i : ℤ)| + |Carry.digit (c r) j * (s : ℤ)| +
          |(v r j : ℤ)| := by
          simp only [S]
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ (m + 2) * s := by linarith
  have hS0 : ∀ r, ∑ j ∈ range L, 2 ^ j * S r j = 0 := by
    intro r
    have hA' := Carry.linear_eq_digits (K := ℤ) Finset.univ (A r) (fun i => (z i : ℤ)) L
      (fun i _ => natAbs_A_lt A c r i)
    have hc' := Carry.sum_digit (c r) L (natAbs_c_lt A c r)
    have hv' : ∑ j ∈ range L, (2 : ℤ) ^ j * (v r j : ℤ) = σ r := by
      have := congrArg (fun n : ℕ => (n : ℤ)) (hvsum r); push_cast at this; exact this
    have : ∑ j ∈ range L, 2 ^ j * S r j =
        ∑ j ∈ range L, 2 ^ j * ∑ i, Carry.digit (A r i) j * (z i : ℤ) -
          (∑ j ∈ range L, 2 ^ j * Carry.digit (c r) j) * s +
          ∑ j ∈ range L, (2 : ℤ) ^ j * (v r j : ℤ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [S]; ring
    simp only [Int.cast_id] at hA'
    rw [this, ← hA', hc', hv', hσ r]; ring
  choose C hC0 hCL hCrec hCb using fun r =>
    Carry.complete (S r) L (((m + 2) * s : ℕ) : ℤ) (by positivity) (fun j _ => hSb r j) (hS0 r)
  -- the values of the base variables
  let piece : ℤ → Fin (m + 2) → ℕ := fun X k => min s (X.toNat - k * s)
  have hpiece : ∀ (X : ℤ), |X| ≤ ((m + 2) * s : ℕ) →
      ∑ k, piece X k = X.toNat ∧ ∑ k, piece (-X) k = (-X).toNat := by
    intro X hX
    generalize hB : (m + 2) * s = B at hX
    have h1 : X.toNat ≤ (m + 2) * s := by
      have := le_abs_self X; rw [hB]; omega
    have h2 : (-X).toNat ≤ (m + 2) * s := by
      have := neg_abs_le X; rw [hB]; omega
    exact ⟨pieces_sum s _ _ h1, pieces_sum s _ _ h2⟩
  let w : BB A c → ℕ
    | Sum.inl i => z i
    | Sum.inr (Sum.inl k) => if k = 0 then s else 0
    | Sum.inr (Sum.inr (Sum.inl (r, j))) => v r j
    | Sum.inr (Sum.inr (Sum.inr (r, j, b, k))) =>
        if b then piece (C r j) k else piece (-C r j) k
  have hw : ∀ b, w b ≤ s := by
    rintro (i | k | ⟨r, j⟩ | ⟨r, j, b, k⟩)
    · exact hz i
    · show (if k = 0 then s else 0) ≤ s; split_ifs <;> omega
    · exact hv r j
    · show (if b then piece (C r j) k else piece (-C r j) k) ≤ s
      split_ifs <;> exact min_le_left _ _
  have wcar : ∀ r (j : Fin (L + 1)),
      ∑ k, w (bcar A c r j true k) = (C r j).toNat ∧
        ∑ k, w (bcar A c r j false k) = (-C r j).toNat := fun r j =>
    hpiece (C r j) (hCb r j (by omega))
  have heq : ∀ rj : R × Fin L, ∑ k : Fin (bpl A c rj + 1), w ((B1 A c rj.1 rj.2).getD k (bzero A c)) =
      ∑ k : Fin (bql A c rj + 1), w ((B2 A c rj.1 rj.2).getD k (bzero A c)) := by
    rintro ⟨r, j⟩
    rw [sum_getD _ _ w (blen1 A c (r, j)), sum_getD _ _ w (blen2 A c (r, j)), sum_B1, sum_B2]
    obtain ⟨c1, c2⟩ := wcar r j.castSucc
    obtain ⟨c3, c4⟩ := wcar r j.succ
    rw [c1, c2, c3, c4]
    have hrec := hCrec r j j.isLt
    have hone' : w (bone A c) = s := by simp [w, bone]
    have hzero' : w (bzero A c) = 0 := by simp [w, bzero]
    have hx : ∀ i, w (bx A c i) = z i := fun i => rfl
    have hdg : w (bdig A c r j) = v r j := rfl
    simp only [hone', hzero', hx, hdg, smul_eq_mul, add_zero]
    have ecs : ((j.castSucc : Fin (L + 1)) : ℕ) = j := rfl
    have esu : ((j.succ : Fin (L + 1)) : ℕ) = j + 1 := rfl
    rw [ecs, esu]
    have t1 : ∀ X : ℤ, (X.toNat : ℤ) - ((-X).toNat : ℤ) = X := int_toNat_sub
    have key : ((∑ i, (Carry.digit (A r i) j).toNat * z i + (-(Carry.digit (c r) j)).toNat * s +
        v r j + (C r j).toNat + (-C r (j + 1)).toNat + (-C r (j + 1)).toNat : ℕ) : ℤ) =
        ((∑ i, (-(Carry.digit (A r i) j)).toNat * z i + (Carry.digit (c r) j).toNat * s +
          (-C r j).toNat + (C r (j + 1)).toNat + (C r (j + 1)).toNat : ℕ) : ℤ) := by
      push_cast
      have e1 : ∀ i, Carry.digit (A r i) j * (z i : ℤ) =
          ((Carry.digit (A r i) j).toNat : ℤ) * z i -
            ((-(Carry.digit (A r i) j)).toNat : ℤ) * z i := fun i => by
        rw [← sub_mul, t1]
      have e2 := t1 (Carry.digit (c r) j)
      have e3 := t1 (C r j)
      have e4 := t1 (C r (j + 1))
      have hsum : ∑ i, Carry.digit (A r i) j * (z i : ℤ) =
          ∑ i, ((Carry.digit (A r i) j).toNat : ℤ) * z i -
            ∑ i, ((-(Carry.digit (A r i) j)).toNat : ℤ) * z i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => e1 i
      simp only [S] at hrec
      linear_combination hrec - hsum - (s : ℤ) * e2 + e3 - 2 * e4
    exact_mod_cast key
  choose U hU using fun rj => sumEq_complete (V := BB A c) (p := bpl A c rj) (q := bql A c rj)
    (s := s) (f := fun k => (B1 A c rj.1 rj.2).getD k (bzero A c))
    (g := fun k => (B2 A c rj.1 rj.2).getD k (bzero A c)) w hw (heq rj)
  let u : BPV A c → ℕ
    | Sum.inl b => w b
    | Sum.inr ⟨rj, a⟩ => U rj (Sum.inr a)
  have hcomp : ∀ rj, u ∘ ιb A c rj = U rj := by
    intro rj; funext x
    rcases x with b | a
    · exact ((hU rj).2 b).symm
    · rfl
  have hzeros : ∀ b ∈ bzeros A c, w b = 0 := by
    intro b hb
    simp only [bzeros, List.mem_cons, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
      true_and, List.mem_append, carL, List.mem_map, List.mem_finRange, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    rcases hb with rfl | ⟨r, bb, hbb, (⟨k, rfl⟩ | ⟨k, rfl⟩)⟩
    · simp [w, bzero]
    · have h0 := hC0 r
      rcases hbb with rfl | rfl <;> simp [w, bcar, piece, h0]
    · have h0 := hCL r
      have h0' : C r (bitLen A c) = 0 := h0
      rcases hbb with rfl | rfl <;> simp [w, bcar, piece, h0']
  refine ⟨u, ⟨?_, ?_⟩, fun i => rfl⟩
  · rw [binProg, Prog.holds_join]
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · refine ⟨by simp, by simp, ?_, ?_⟩
      · intro x hx; simp at hx; subst hx; show w (bone A c) = s; simp [w, bone]
      · intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
        exact hzeros b hb
    · obtain ⟨rj, -, rfl⟩ := List.mem_map.1 hP
      rw [Prog.holds_map, hcomp rj]
      exact (hU rj).1.1
  · rintro (b | ⟨rj, a⟩)
    · exact ⟨Nat.zero_le _, hw b⟩
    · exact ⟨Nat.zero_le _, ((hU rj).1.2 (Sum.inr a)).2⟩

/-! ### Size -/

lemma toNat_digit_le (a : ℤ) (j : ℕ) : (Carry.digit a j).toNat ≤ 1 ∧ (-(Carry.digit a j)).toNat ≤ 1 := by
  have := abs_le.1 (Carry.abs_digit_le a j)
  omega

lemma len_flatMap_le {B : Type} (n K : ℕ) (f : Fin n → List B) (h : ∀ i, (f i).length ≤ K) :
    ((List.finRange n).flatMap f).length ≤ n * K := by
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul ((List.finRange n).map fun i => (f i).length) K
    (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact h i)
  simpa using this

lemma len_B1 (r : R) (j : Fin (bitLen A c)) : (B1 A c r j).length ≤ 4 * (m + 3) := by
  have h1 := len_flatMap_le m 1 (fun i => List.replicate (Carry.digit (A r i) j).toNat (bx A c i))
    (fun i => by simpa using (toNat_digit_le (A r i) j).1)
  have h2 := (toNat_digit_le (c r) j).2
  simp only [B1, carL, List.length_append, List.length_replicate, List.length_map,
    List.length_finRange, List.length_cons, List.length_nil] at h1 ⊢
  omega

lemma len_B2 (r : R) (j : Fin (bitLen A c)) : (B2 A c r j).length ≤ 4 * (m + 3) := by
  have h1 := len_flatMap_le m 1
    (fun i => List.replicate (-(Carry.digit (A r i) j)).toNat (bx A c i))
    (fun i => by simpa using (toNat_digit_le (A r i) j).2)
  have h2 := (toNat_digit_le (c r) j).1
  simp only [B2, carL, List.length_append, List.length_replicate, List.length_map,
    List.length_finRange, List.length_cons, List.length_nil] at h1 ⊢
  omega

lemma bpl_le (rj : R × Fin (bitLen A c)) : bpl A c rj + 1 ≤ 4 * (m + 3) := by
  rw [← blen1]; exact len_B1 A c rj.1 rj.2

lemma bql_le (rj : R × Fin (bitLen A c)) : bql A c rj + 1 ≤ 4 * (m + 3) := by
  rw [← blen2]; exact len_B2 A c rj.1 rj.2

lemma sumEq_len {V : Type} {p q : ℕ} (f : Fin (p + 1) → V) (g : Fin (q + 1) → V) :
    (sumEq f g).eqs.length = 2 * (p + 1) + 2 * (q + 1) ∧
      (sumEq f g).adds.length = (p + 1) * q + (q + 1) * p := by
  constructor
  · simp [sumEq]; ring
  · simp only [sumEq, List.length_append, List.length_flatMap, List.length_map,
      List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The size parameter `(|R| + 1) (L + 1) (m + 3)²`. -/
def bsize : ℕ := (Fintype.card R + 1) * (bitLen A c + 1) * (m + 3) ^ 2

lemma sum_rj_le (f : R × Fin (bitLen A c) → ℕ) (K : ℕ) (h : ∀ rj, f rj ≤ K) :
    ((Finset.univ : Finset (R × Fin (bitLen A c))).toList.map f).sum ≤
      Fintype.card R * bitLen A c * K := by
  rw [Finset.sum_map_toList]
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (R × Fin (bitLen A c))) f K
    (fun x _ => h x)
  simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this

lemma binProg_eqs_len : (binProg A c).eqs.length ≤ 16 * bsize A c := by
  simp only [binProg, Prog.join, List.flatMap_cons, List.length_append, List.length_flatMap,
    List.map_map, List.length_nil, zero_add]
  have := sum_rj_le A c ((List.length ∘ Prog.eqs) ∘ fun rj =>
      (sumEq (fun k => (B1 A c rj.1 rj.2).getD k (bzero A c))
        (fun k => (B2 A c rj.1 rj.2).getD k (bzero A c))).map (ιb A c rj)) (16 * (m + 3))
    (fun rj => by
      simp only [Function.comp, Prog.map, List.length_map]
      rw [(sumEq_len _ _).1]; have := bpl_le A c rj; have := bql_le A c rj; omega)
  refine this.trans ?_
  unfold bsize
  have h1 : (m + 3) ≤ (m + 3) ^ 2 := by nlinarith
  have h2 : bitLen A c ≤ bitLen A c + 1 := by omega
  have h3 : Fintype.card R ≤ Fintype.card R + 1 := by omega
  calc Fintype.card R * bitLen A c * (16 * (m + 3))
      ≤ (Fintype.card R + 1) * (bitLen A c + 1) * (16 * (m + 3) ^ 2) := by gcongr
    _ = 16 * ((Fintype.card R + 1) * (bitLen A c + 1) * (m + 3) ^ 2) := by ring

lemma binProg_adds_len : (binProg A c).adds.length ≤ 32 * bsize A c := by
  simp only [binProg, Prog.join, List.flatMap_cons, List.length_append, List.length_flatMap,
    List.map_map, List.length_nil, zero_add]
  have := sum_rj_le A c ((List.length ∘ Prog.adds) ∘ fun rj =>
      (sumEq (fun k => (B1 A c rj.1 rj.2).getD k (bzero A c))
        (fun k => (B2 A c rj.1 rj.2).getD k (bzero A c))).map (ιb A c rj)) (32 * (m + 3) ^ 2)
    (fun rj => by
      simp only [Function.comp, Prog.map, List.length_map]
      rw [(sumEq_len _ _).2]
      have hp := bpl_le A c rj; have hq := bql_le A c rj
      nlinarith)
  refine this.trans ?_
  unfold bsize
  calc Fintype.card R * bitLen A c * (32 * (m + 3) ^ 2)
      ≤ (Fintype.card R + 1) * (bitLen A c + 1) * (32 * (m + 3) ^ 2) := by gcongr <;> omega
    _ = 32 * ((Fintype.card R + 1) * (bitLen A c + 1) * (m + 3) ^ 2) := by ring

lemma binProg_fulls_len : (binProg A c).fulls.length = 1 := by
  simp [binProg, Prog.join, Prog.map, sumEq]

lemma binProg_zeros_len : (binProg A c).zeros.length ≤ 4 * bsize A c := by
  simp only [binProg, Prog.join, List.flatMap_cons, List.length_append, List.length_flatMap,
    List.length_map, Prog.map, sumEq, List.map_nil]
  simp only [List.map_map, Function.comp_def, List.length_nil, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_zero, add_zero]
  have hz : (bzeros A c).length ≤ 1 + Fintype.card R * (4 * (m + 2)) := by
    simp only [bzeros, List.length_cons, List.length_flatMap, carL, List.flatMap_cons,
      List.flatMap_nil, List.length_append, List.length_map, List.length_finRange,
      List.append_nil]
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    linarith
  refine hz.trans ?_
  unfold bsize
  have hm : m + 3 ≤ (m + 3) ^ 2 := by nlinarith
  have hRL : Fintype.card R + 1 ≤ (Fintype.card R + 1) * (bitLen A c + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have : (Fintype.card R + 1) * (m + 3) ≤
      (Fintype.card R + 1) * (bitLen A c + 1) * (m + 3) ^ 2 := Nat.mul_le_mul hRL hm
  nlinarith

lemma card_BPV : Fintype.card (BPV A c) ≤ 60 * bsize A c := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [BB, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hs : ∑ rj : R × Fin (bitLen A c), (bpl A c rj + 1) * (bql A c rj + 1) * 3 ≤
      Fintype.card R * bitLen A c * (48 * (m + 3) ^ 2) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (R × Fin (bitLen A c)))
      (fun rj => (bpl A c rj + 1) * (bql A c rj + 1) * 3) (48 * (m + 3) ^ 2) (fun rj _ => by
        have hp := bpl_le A c rj; have hq := bql_le A c rj
        nlinarith)
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using this
  unfold bsize
  set R' := Fintype.card R
  have hs' : ∑ rj : R × Fin (bitLen A c), (bpl A c rj + 1) * ((bql A c rj + 1) * 3) ≤
      R' * (bitLen A c) * (48 * (m + 3) ^ 2) := by simpa only [mul_assoc] using hs
  set P := (R' + 1) * ((bitLen A c) + 1) * (m + 3) ^ 2 with hPdef
  have hm : m + 3 ≤ (m + 3) ^ 2 := by nlinarith
  have hRL : 1 ≤ (R' + 1) * ((bitLen A c) + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hP1 : m + 2 ≤ P := by
    have : 1 * (m + 3) ≤ (R' + 1) * ((bitLen A c) + 1) * (m + 3) ^ 2 := Nat.mul_le_mul hRL hm
    omega
  have hP2 : R' * (bitLen A c) ≤ P := by
    have : R' * (bitLen A c) ≤ (R' + 1) * ((bitLen A c) + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h1 : 1 ≤ (m + 3) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc R' * (bitLen A c) ≤ (R' + 1) * ((bitLen A c) + 1) * 1 := by omega
      _ ≤ P := Nat.mul_le_mul_left _ h1
  have hP3 : R' * (((bitLen A c) + 1) * (2 * (m + 2))) ≤ 2 * P := by
    have : m + 2 ≤ (m + 3) ^ 2 := by omega
    calc R' * (((bitLen A c) + 1) * (2 * (m + 2))) = 2 * (R' * ((bitLen A c) + 1) * (m + 2)) := by ring
      _ ≤ 2 * ((R' + 1) * ((bitLen A c) + 1) * (m + 3) ^ 2) := by gcongr; omega
  have hP4 : R' * (bitLen A c) * (48 * (m + 3) ^ 2) ≤ 48 * P := by
    calc R' * (bitLen A c) * (48 * (m + 3) ^ 2) = 48 * (R' * (bitLen A c) * (m + 3) ^ 2) := by ring
      _ ≤ 48 * ((R' + 1) * ((bitLen A c) + 1) * (m + 3) ^ 2) := by gcongr <;> omega
  omega

end Binary

end FracDenom.Count
