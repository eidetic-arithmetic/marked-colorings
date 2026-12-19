/-
A count program for one inequality, of size linear in the number of ones in the binary
expansions of its coefficients plus the number of binary positions.

A coefficient `a` contributes its variable once to every position where the binary expansion of
`|a|` has a one.  The two sides of `∑ a⁺ x + d⁻ s + slack = ∑ a⁻ x + d⁺ s` are summed by the
networks of `CarrySave.lean`, and their digits are compared by signed carries.  The slack, the
partial sums in one trial and the comparison carries are those of `LinearRows.lean`.
-/
import FracDenom.CarrySave
import FracDenom.SparseProgram

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.CarrySave

open _root_.FracDenom.Count Lin Base3

/-- The number of ones in the binary expansion. -/
def popcount (a : ℕ) : ℕ := (Nat.digits 2 a).sum

section Row

variable {k : ℕ} (a : Unit → Fin k → ℤ) (d : Unit → ℤ)

/-- Inputs of both networks: coordinates, the constants `s` and `0`, slack digits. -/
abbrev In (k n : ℕ) := Fin k ⊕ Bool ⊕ Fin n

/-- The variables in position `j` of side `b`. -/
noncomputable def colv (n : ℕ) (b : Bool) (j : Fin n) : List (In k n) :=
  ((univ.filter fun i : Fin k => dig (cp b (a () i)) j = 1).toList.map Sum.inl) ++
    ((if dig (cp (!b) (d ())) j = 1 then [Sum.inr (Sum.inl true)] else []) ++
      if b then [Sum.inr (Sum.inr j)] else [])

lemma dig_ite {K : Type} [Semiring K] (c j : ℕ) (x : K) :
    (if dig c j = 1 then x else 0) = (dig c j : K) * x := by
  have := dig_le c j
  by_cases h : dig c j = 1
  · simp [h]
  · have : dig c j = 0 := by omega
    simp [this]

lemma ls_colv {K : Type} [CommSemiring K] (n : ℕ) (b : Bool) (j : Fin n) (u : In k n → K) :
    ls u (colv a d n b j) = ∑ i, (dig (cp b (a () i)) j : K) * u (Sum.inl i) +
      (dig (cp (!b) (d ())) j : K) * u (Sum.inr (Sum.inl true)) +
        if b then u (Sum.inr (Sum.inr j)) else 0 := by
  unfold colv
  rw [ls_append, ls_append, ls_map, ← dig_ite, add_assoc]
  congr 1
  · unfold ls
    rw [Finset.sum_map_toList, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => dig_ite _ _ _
  · congr 1 <;> split_ifs <;> simp

lemma sum_dig_fin {K : Type} [CommSemiring K] {n c : ℕ} (h : c < 2 ^ n) :
    ∑ j : Fin n, (2 : K) ^ j.val * (dig c j : K) = c := by
  have := sum_dig h
  rw [Finset.sum_range] at this
  exact_mod_cast congrArg (Nat.cast : ℕ → K) this

/-- The weighted sum of a side. -/
lemma weighted {K : Type} [CommSemiring K] (n : ℕ) (b : Bool) (u : In k n → K)
    (ha : ∀ i, cp b (a () i) < 2 ^ n) (hd : cp (!b) (d ()) < 2 ^ n) :
    ∑ j : Fin n, 2 ^ j.val * ls u (colv a d n b j) =
      ∑ i, (cp b (a () i) : K) * u (Sum.inl i) +
        (cp (!b) (d ()) : K) * u (Sum.inr (Sum.inl true)) +
        if b then ∑ j : Fin n, 2 ^ j.val * u (Sum.inr (Sum.inr j)) else 0 := by
  simp only [ls_colv, mul_add, Finset.sum_add_distrib, Finset.mul_sum, ← mul_assoc]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, sum_dig_fin (ha i)]
    · rw [← Finset.sum_mul, sum_dig_fin hd]
  · cases b <;> simp

lemma card_dig (c j : ℕ) : (if dig c j = 1 then 1 else 0) = dig c j := by
  have := dig_le c j; split_ifs <;> omega

lemma length_colv (n : ℕ) (b : Bool) (j : Fin n) : (colv a d n b j).length =
    ∑ i, dig (cp b (a () i)) j + dig (cp (!b) (d ())) j + if b then 1 else 0 := by
  unfold colv
  rw [List.length_append, List.length_append, List.length_map, Finset.length_toList,
    Finset.card_filter, ← add_assoc]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun i _ => card_dig _ _
    · by_cases h : dig (cp (!b) (d ())) j = 1
      · simp [h]
      · have := dig_le (cp (!b) (d ())) j
        simp [h]; omega
  · split_ifs <;> rfl

/-- The ones of the coefficients and of the right side. -/
def ones : ℕ := ∑ i, popcount (a () i).natAbs + popcount (d ()).natAbs

lemma popcount_cp (c : ℤ) : popcount (cp true c) + popcount (cp false c) = popcount c.natAbs := by
  rcases le_total 0 c with h | h
  · have h1 : cp true c = c.natAbs := by simp [cp]; omega
    have h2 : cp false c = 0 := by simp [cp, h]
    rw [h1, h2]; simp [popcount]
  · have h1 : cp true c = 0 := by simp [cp, h]
    have h2 : cp false c = c.natAbs := by simp [cp]; omega
    rw [h1, h2]; simp [popcount]

lemma cp_lt_len (b : Bool) : (∀ i, cp b (a () i) < 2 ^ len a d) ∧ cp (!b) (d ()) < 2 ^ len a d := by
  have h := two_Mr_lt a d ()
  have h0 : ∀ i, (a () i).natAbs ≤ Mr a d () := fun i =>
    (Finset.single_le_sum (f := fun i => (a () i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  have h1 : (d ()).natAbs ≤ Mr a d () := Nat.le_add_left _ _
  exact ⟨fun i => by have := cp_le b (a () i); have := h0 i; omega,
    by have := cp_le (!b) (d ()); omega⟩

lemma total_length : (∑ j, (colv a d (len a d) true j).length) +
    ∑ j, (colv a d (len a d) false j).length = ones a d + len a d := by
  have key : ∀ b, ∑ j, (colv a d (len a d) b j).length = ∑ i, popcount (cp b (a () i)) +
      popcount (cp (!b) (d ())) + if b then len a d else 0 := by
    intro b
    obtain ⟨h1, h2⟩ := cp_lt_len a d b
    simp only [length_colv, Finset.sum_add_distrib]
    rw [Finset.sum_comm, sum_dig_eq h2, Finset.sum_congr rfl fun i _ => sum_dig_eq (h1 i)]
    cases b <;> simp [popcount]
  rw [key, key]
  unfold ones
  rw [← popcount_cp (d ()), Finset.sum_congr rfl fun i _ => (popcount_cp (a () i)).symm,
    Finset.sum_add_distrib]
  simp only [Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
  omega

/-- **One row.** -/
theorem rowProgram : ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : Prog V)
    (v : Fin k → V) (port : V → Option (Fin k)), (∀ w i, port w = some i ↔ w = v i) ∧
    (∀ (s : ℝ) (u : V → ℝ), P.Sol s u → ∑ i, (a () i : ℝ) * u (v i) ≤ d () * s) ∧
    (∀ (s : ℕ) (z : Fin k → ℕ), (∀ i, z i ≤ s) → ∑ i, a () i * (z i : ℤ) ≤ d () * s →
      ∃ u : V → ℕ, P.Sol s u ∧ ∀ i, u (v i) = z i) ∧
    cost P ≤ 51 + 9 * k + 1338 * ones a d + 2685 * len a d := by
  classical
  let n := len a d
  let z0 : In k n := Sum.inr (Sum.inl false)
  obtain ⟨A₁, i1, i2, Q₁, Z₁, o₁, hA₁, hQ₁, hs₁, hc₁⟩ := network n z0 (colv a d n true) []
  obtain ⟨A₂, j1, j2, Q₂, Z₂, o₂, hA₂, hQ₂, hs₂, hc₂⟩ := network n z0 (colv a d n false) []
  let B := In k n ⊕ ((A₁ ⊕ A₂) ⊕ (Bool × Fin (n + 1)))
  let f₁ : In k n ⊕ A₁ → B := Sum.map id (Sum.inl ∘ Sum.inl)
  let f₂ : In k n ⊕ A₂ → B := Sum.map id (Sum.inl ∘ Sum.inr)
  let car : Bool → Fin (n + 1) → B := fun b j => Sum.inr (Sum.inr (b, j))
  let cmp : Fin n → Eq4 B := fun j =>
    (![f₁ (o₁ j), car true j.castSucc, car false j.succ, car false j.succ],
      ![f₂ (o₂ j), car false j.castSucc, car true j.succ, car true j.succ])
  let Q : List (Eq4 B) := Q₁.map (ren f₁) ++ Q₂.map (ren f₂)
  let Gt := Fin Q.length ⊕ Fin n
  let eq : Gt → Eq4 B := Sum.elim Q.get cmp
  let Z : B → Prop := fun w => w = Sum.inl z0 ∨ w ∈ Z₁.map f₁ ∨ w ∈ Z₂.map f₂ ∨
    ∃ b, w = car b 0 ∨ w = car b (Fin.last n)
  let P := eqProg (fun g => (eq g).1) (fun g => (eq g).2) (Sum.inl (Sum.inr (Sum.inl true)) : B) Z
  let v : Fin k → EV B Gt := fun i => Sum.inl (Sum.inl (Sum.inl i))
  let port : EV B Gt → Option (Fin k) := fun w => match w with
    | Sum.inl (Sum.inl (Sum.inl i)) => some i
    | _ => none
  refine ⟨EV B Gt, inferInstance, inferInstance, P, v, port, ?_, ?_, ?_, ?_⟩
  · rintro (((i | i) | i) | i) j
    · exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
    all_goals exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  · intro s u hu
    obtain ⟨h1, h0, he⟩ := eqProg_sound _ _ _ _ hu.1
    let w : B → ℝ := fun b => u (Sum.inl b)
    have hQ : ∀ q ∈ Q, Ok w q := fun q hq => by
      obtain ⟨i, hi⟩ := List.get_of_mem hq
      rw [← hi]; exact he (Sum.inl i)
    have hz : w (Sum.inl z0) = 0 := h0 _ (Or.inl rfl)
    have r₁ := hs₁ (w ∘ f₁) hz
      (fun x hx => h0 _ (Or.inr (Or.inl (List.mem_map_of_mem hx))))
      (fun q hq => hQ _ (List.mem_append_left _ (List.mem_map_of_mem hq)))
    have r₂ := hs₂ (w ∘ f₂) hz
      (fun x hx => h0 _ (Or.inr (Or.inr (Or.inl (List.mem_map_of_mem hx)))))
      (fun q hq => hQ _ (List.mem_append_right _ (List.mem_map_of_mem hq)))
    have e₁ : (w ∘ f₁) ∘ Sum.inl = w ∘ Sum.inl := rfl
    have e₂ : (w ∘ f₂) ∘ Sum.inl = w ∘ Sum.inl := rfl
    rw [e₁, ls_nil, zero_add, weighted a d n true _ (cp_lt_len a d true).1 (cp_lt_len a d true).2]
      at r₁
    rw [e₂, ls_nil, zero_add, weighted a d n false _ (cp_lt_len a d false).1
      (cp_lt_len a d false).2] at r₂
    have hcmp : ∑ j : Fin n, 2 ^ j.val * w (f₂ (o₂ j)) =
        ∑ j : Fin n, 2 ^ j.val * w (f₁ (o₁ j)) + ∑ j : Fin n, 2 ^ j.val * (0 : ℝ) := by
      refine telescope_fin _ _ _ (fun j => w (car true j) - w (car false j)) ?_ ?_ fun j => ?_
      · show w (car true 0) - w (car false 0) = 0
        rw [show w (car true 0) = 0 from h0 _ (Or.inr (Or.inr (Or.inr ⟨true, Or.inl rfl⟩))),
          show w (car false 0) = 0 from h0 _ (Or.inr (Or.inr (Or.inr ⟨false, Or.inl rfl⟩))),
          sub_zero]
      · show w (car true (Fin.last n)) - w (car false (Fin.last n)) = 0
        rw [show w (car true (Fin.last n)) = 0 from
            h0 _ (Or.inr (Or.inr (Or.inr ⟨true, Or.inr rfl⟩))),
          show w (car false (Fin.last n)) = 0 from
            h0 _ (Or.inr (Or.inr (Or.inr ⟨false, Or.inr rfl⟩))), sub_zero]
      · have : w (f₁ (o₁ j)) + w (car true j.castSucc) + w (car false j.succ) +
            w (car false j.succ) = w (f₂ (o₂ j)) + w (car false j.castSucc) +
            w (car true j.succ) + w (car true j.succ) := by
          have := he (Sum.inr j)
          simpa [eq, cmp, Fin.sum_univ_four, w] using this
        linarith
    have r₁' : ∑ j : Fin n, 2 ^ j.val * w (f₁ (o₁ j)) = _ := r₁
    have r₂' : ∑ j : Fin n, 2 ^ j.val * w (f₂ (o₂ j)) = _ := r₂
    rw [r₁', r₂'] at hcmp
    have hone : w (Sum.inl (Sum.inr (Sum.inl true))) = s := h1
    have hsl : 0 ≤ ∑ j : Fin n, 2 ^ j.val * w (Sum.inl (Sum.inr (Sum.inr j))) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hu.2 _).1
    simp only [Function.comp_apply, hone, Bool.not_true, Bool.not_false, ite_true,
      Bool.false_eq_true, ite_false, mul_zero, Finset.sum_const_zero, add_zero] at hcmp
    have hA : ∑ i, (a () i : ℝ) * u (v i) = ∑ i, (cp true (a () i) : ℝ) * w (Sum.inl (Sum.inl i)) -
        ∑ i, (cp false (a () i) : ℝ) * w (Sum.inl (Sum.inl i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((cp true (a () i) : ℝ)) - cp false (a () i) = a () i := by
        exact_mod_cast cp_sub (a () i)
      rw [← this]; ring
    have hd : (d () : ℝ) * s = cp true (d ()) * s - cp false (d ()) * s := by
      have : ((cp true (d ()) : ℝ)) - cp false (d ()) = d () := by exact_mod_cast cp_sub (d ())
      rw [← this]; ring
    rw [hA, hd]; linarith
  · intro s z hz hA
    have hA' : ∀ r : Unit, ∑ i, a r i * (z i : ℤ) ≤ d r * s := fun _ => hA
    let S : Bool → ℕ → ℕ := fun b t => pt a d s z () b (k + 2) t
    have hS : ∀ b t, S b t < 2 ^ n := fun b t =>
      lt_of_le_of_lt (pt_le a d s z () b _ _) (two_Mr_lt a d ())
    -- the inputs in trial `t`
    let β : ℕ → In k n → ℕ := fun t => Sum.elim (fun i => if t < z i then 1 else 0)
      (Sum.elim (fun b => if b then 1 else 0) fun j => dig (sl a d s z () t) j)
    have hβ : ∀ t x, β t x ≤ 1 := by
      rintro t (i | b | j)
      · show (if t < z i then 1 else 0) ≤ 1; split_ifs <;> omega
      · show (if b then 1 else 0) ≤ 1; split_ifs <;> omega
      · exact dig_le _ _
    have hslt : ∀ t, sl a d s z () t < 2 ^ n := fun t => by
      have h1 : sl a d s z () t ≤ Mr a d () := min_le_left _ _
      have := two_Mr_lt a d ()
      show _ < 2 ^ len a d
      omega
    have hside : ∀ b, ∀ t < s, ∑ j : Fin n, 2 ^ j.val * ls (β t) (colv a d n b j) = S b t := by
      intro b t ht
      rw [weighted a d n b _ (cp_lt_len a d b).1 (cp_lt_len a d b).2]
      have : S b t = ∑ i : Fin (k + 2), ad a d s z () b i t :=
        Finset.sum_congr rfl fun i _ => by rw [ite_eq_left i.isLt]
      rw [this, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ¬ (i.val = k + 1) := by omega
          simp [β, ad, vl, cf, h1]
        · simp [β, ad, vl, cf, ht]
      · cases b
        · simp [ad]
        · have := sum_dig_fin (K := ℕ) (hslt t)
          simpa [β, ad] using this
    choose α₁ hα₁ hZ₁ hok₁ using fun t : Fin s => hc₁ (β t) rfl (hβ t) (by
      rw [ls_nil, zero_add, hside true t t.isLt]; exact hS _ _)
    choose α₂ hα₂ hZ₂ hok₂ using fun t : Fin s => hc₂ (β t) rfl (hβ t) (by
      rw [ls_nil, zero_add, hside false t t.isLt]; exact hS _ _)
    have hout₁ : ∀ (t : Fin s) (j : Fin n), Sum.elim (β t) (α₁ t) (o₁ j) = dig (S true t) j := by
      intro t j
      have h := hs₁ (Sum.elim (β t) (α₁ t)) rfl (hZ₁ t) (hok₁ t)
      have e : Sum.elim (β t) (α₁ t) ∘ Sum.inl = β t := rfl
      rw [e, ls_nil, zero_add, hside true t t.isLt] at h
      rw [← h]
      exact (dig_sum_bits (fun j => Sum.elim (β t) (α₁ t) (o₁ j)) (fun j => by
        rcases o₁ j with x | x; exacts [hβ t x, hα₁ t x]) j).symm
    have hout₂ : ∀ (t : Fin s) (j : Fin n), Sum.elim (β t) (α₂ t) (o₂ j) = dig (S false t) j := by
      intro t j
      have h := hs₂ (Sum.elim (β t) (α₂ t)) rfl (hZ₂ t) (hok₂ t)
      have e : Sum.elim (β t) (α₂ t) ∘ Sum.inl = β t := rfl
      rw [e, ls_nil, zero_add, hside false t t.isLt] at h
      rw [← h]
      exact (dig_sum_bits (fun j => Sum.elim (β t) (α₂ t) (o₂ j)) (fun j => by
        rcases o₂ j with x | x; exacts [hβ t x, hα₂ t x]) j).symm
    let w : B → ℕ := Sum.elim (fun x => ∑ t : Fin s, β t x) (Sum.elim
      (Sum.elim (fun x => ∑ t, α₁ t x) (fun x => ∑ t, α₂ t x))
      (fun p => cp p.1 (cc a d s z () p.2)))
    have hw₁ : ∀ x, w (f₁ x) = ∑ t : Fin s, Sum.elim (β t) (α₁ t) x := by rintro (x | x) <;> rfl
    have hw₂ : ∀ x, w (f₂ x) = ∑ t : Fin s, Sum.elim (β t) (α₂ t) x := by rintro (x | x) <;> rfl
    have hbits : ∀ g : Fin s → ℕ, (∀ t, g t ≤ 1) → ∑ t, g t ≤ s := fun g hg => by
      calc ∑ t, g t ≤ ∑ _t : Fin s, 1 := Finset.sum_le_sum fun t _ => hg t
        _ = s := by simp
    obtain ⟨hcc0, hccn, hcc, hccb⟩ := cc_spec a d hz () hA
    have hwle : ∀ b, w b ≤ s := by
      rintro (x | (x | x) | ⟨b, j⟩)
      · exact hbits _ fun t => hβ t x
      · exact hbits _ fun t => hα₁ t x
      · exact hbits _ fun t => hα₂ t x
      · have h1 := hccb j (by have := j.isLt; omega)
        have h2 : (cp b (cc a d s z () j) : ℤ) ≤ |cc a d s z () j| := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast cp_le b _
        show cp b (cc a d s z () j) ≤ s
        omega
    have hzero : ∀ b, Z b → w b = 0 := by
      rintro b (rfl | h | h | ⟨b', rfl | rfl⟩)
      · simp [w, β, z0]
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        rw [hw₁]; exact Finset.sum_eq_zero fun t _ => hZ₁ t x hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
        rw [hw₂]; exact Finset.sum_eq_zero fun t _ => hZ₂ t x hx
      · show cp b' (cc a d s z () 0) = 0
        rw [hcc0]; cases b' <;> rfl
      · show cp b' (cc a d s z () (Fin.last n).val) = 0
        rw [Fin.val_last, hccn]; cases b' <;> rfl
    have heqs : ∀ g, Ok w (eq g) := by
      rintro (i | j)
      · show Ok w (Q.get i)
        have hm := List.get_mem Q i
        rcases List.mem_append.1 hm with h | h
        · obtain ⟨q, hq, he⟩ := List.mem_map.1 h
          rw [← he]
          show ∑ i, w (f₁ (q.1 i)) = ∑ i, w (f₁ (q.2 i))
          simp only [hw₁]
          rw [Finset.sum_comm, Finset.sum_comm (f := fun i (t : Fin s) => Sum.elim (β t) (α₁ t) (q.2 i))]
          exact Finset.sum_congr rfl fun t _ => hok₁ t q hq
        · obtain ⟨q, hq, he⟩ := List.mem_map.1 h
          rw [← he]
          show ∑ i, w (f₂ (q.1 i)) = ∑ i, w (f₂ (q.2 i))
          simp only [hw₂]
          rw [Finset.sum_comm, Finset.sum_comm (f := fun i (t : Fin s) => Sum.elim (β t) (α₂ t) (q.2 i))]
          exact Finset.sum_congr rfl fun t _ => hok₂ t q hq
      · have h := hcc j j.isLt
        have h1 := cp_sub (cc a d s z () j)
        have h2 := cp_sub (cc a d s z () (j + 1))
        have g₁ : w (f₁ (o₁ j)) = tot s fun t => dig (pt a d s z () true (k + 2) t) j := by
          rw [hw₁]; exact Finset.sum_congr rfl fun t _ => hout₁ t j
        have g₂ : w (f₂ (o₂ j)) = tot s fun t => dig (pt a d s z () false (k + 2) t) j := by
          rw [hw₂]; exact Finset.sum_congr rfl fun t _ => hout₂ t j
        have c₁ : ∀ b, w (car b j.castSucc) = cp b (cc a d s z () j) := fun _ => rfl
        have c₂ : ∀ b, w (car b j.succ) = cp b (cc a d s z () (j + 1)) := fun _ => rfl
        simp only [Ok, eq, cmp, Sum.elim_inr, Fin.sum_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, c₁, c₂, g₁, g₂]
        omega
    obtain ⟨u, hu, hub⟩ := eqProg_complete (fun g => (eq g).1) (fun g => (eq g).2)
      (Sum.inl (Sum.inr (Sum.inl true)) : B) Z w hwle (by simp [w, β]) hzero heqs
    refine ⟨u, hu, fun i => ?_⟩
    rw [hub]
    show ∑ t : Fin s, (if t.val < z i then 1 else 0) = z i
    simpa using tot_initial (k := 1) s (hz i)
  · obtain ⟨h1, h2, h3, h4⟩ := eqProg_sizes (fun g => (eq g).1) (fun g => (eq g).2)
      (Sum.inl (Sum.inr (Sum.inl true)) : B) Z
    have ht := total_length a d
    have h4 : P.zeros.length ≤ Fintype.card B := h4
    simp only [List.length_nil, zero_add] at hA₁ hA₂ hQ₁ hQ₂
    have hG : Fintype.card Gt = Q₁.length + Q₂.length + n := by simp [Gt, Q]
    have hB : Fintype.card B = k + (2 + n) + ((Fintype.card A₁ + Fintype.card A₂) +
        2 * (n + 1)) := by simp [B, In]
    have hE : Fintype.card (EV B Gt) = Fintype.card B + 48 * Fintype.card Gt := by
      simp only [EV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    show 12 + 6 * Fintype.card (EV B Gt) + 6 * P.eqs.length + 39 * P.adds.length +
      3 * P.fulls.length + 3 * P.zeros.length ≤ _
    rw [h1, h2, h3, hE]
    show _ ≤ 51 + 9 * k + 1338 * ones a d + 2685 * n
    have ht' : (∑ j, (colv a d n true j).length) + ∑ j, (colv a d n false j).length =
      ones a d + n := ht
    omega

end Row

end FracDenom.CarrySave
