/- Reuse the existing shared Walsh circuit as a bank of multipliers.
   Only equality of the first row's positive and negative counts is needed;
   the second application of Walsh is exposed on two output wires per row. -/
import FracDenom.KeyProof
import FracDenom.TrialHistogram

open Finset
namespace FracDenom.WalshCircuit
variable {h : ℕ}

def xRead (τ : WV h → Bool) (i : A h) : ℝ := ind (tX τ && D τ i)
def yRead (τ : WV h → Bool) (i : A h) : ℝ :=
  ind (tYp τ && D τ i) - ind (tYm τ && D τ i)

lemma row2_bank_diff (τ : WV h → Bool) (i : A h) :
    ind (val τ (.row2 i 2)) - ind (val τ (.row2 i 5)) =
      ∑ j, Wr i j * yRead τ j := by
  have hs : ∑ j, Wr i j * yRead τ j =
      Wr i (adr τ) * ind (tYp τ) - Wr i (adr τ) * ind (tYm τ) := by
    simp_rw [yRead,mul_sub,Finset.sum_sub_distrib,D_eq τ,Wr_sum]
  rw [hs,Wr_adr]
  change ind ((tYp τ && !Q τ i) || (tYm τ && Q τ i)) -
    ind ((tYp τ && Q τ i) || (tYm τ && !Q τ i)) = _
  unfold tYp tYm tN12
  cases τ (.tag 0) <;> cases τ (.tag 1) <;> cases τ (.tag 2) <;>
    cases Q τ i <;> simp [ind]

/-- The multiplier bank's real soundness: two count wires give the signed
difference r times each address count. The first row's count equalities, not
half quotas or a fixed terminal, enforce the Walsh transform. -/
theorem bank_sound {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → WV h → Bool)
    (hval : ∀ o, p o ≠ 0 → σ o = val (σ o))
    (heq : ∀ i, Ex p σ (fun τ => ind (τ (.row1 i 2))) =
      Ex p σ (fun τ => ind (τ (.row1 i 5)))) (i : A h) :
    Ex p σ (fun τ => ind (τ (.row2 i 2))) - Ex p σ (fun τ => ind (τ (.row2 i 5))) =
      (2 ^ h : ℝ) * Ex p σ (fun τ => xRead τ i) := by
  have hv (v : WV h) : Ex p σ (fun τ => ind (τ v)) =
      Ex p σ (fun τ => ind (val τ v)) :=
    Ex_congr p σ fun o ho => congrArg (fun τ => ind (τ v)) (hval o ho)
  let x : A h → ℝ := fun j => Ex p σ (fun τ => xRead τ j)
  let y : A h → ℝ := fun j => Ex p σ (fun τ => yRead τ j)
  let z : A h → ℝ := fun j => Ex p σ (fun τ => ind (τ (.row2 j 2))) -
      Ex p σ (fun τ => ind (τ (.row2 j 5)))
  have hy : ∀ j, y j = ∑ k, Wr j k * x k := by
    intro j
    have he := heq j
    rw [hv,hv] at he
    have hd : Ex p σ (fun τ => ind (pos1 τ j) - ind (neg1 τ j)) = 0 := by
      rw [Ex_sub,sub_eq_zero]
      exact he
    simp_rw [row1_diff] at hd
    rw [Ex_sub,Ex_wsum] at hd
    change y j - ∑ k, Wr j k * x k = 0 at hd
    linarith
  have hz : ∀ j, z j = ∑ k, Wr j k * y k := by
    intro j
    unfold z
    rw [hv,hv,← Ex_sub]
    simp_rw [row2_bank_diff,Ex_wsum,y]
  exact walsh_double' hy hz i

/-- Equality of the first row's count wires is precisely the signed Walsh equation. -/
theorem bank_first_iff {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (σ : Ω → WV h → Bool)
    (hval : ∀ o, p o ≠ 0 → σ o = val (σ o)) (i : A h) :
    Ex p σ (fun τ => ind (τ (.row1 i 2))) =
      Ex p σ (fun τ => ind (τ (.row1 i 5))) ↔
    Ex p σ (fun τ => yRead τ i) = ∑ j, Wr i j * Ex p σ (fun τ => xRead τ j) := by
  have hv (v : WV h) : Ex p σ (fun τ => ind (τ v)) =
      Ex p σ (fun τ => ind (val τ v)) :=
    Ex_congr p σ fun o ho => congrArg (fun τ => ind (τ v)) (hval o ho)
  rw [hv,hv,← sub_eq_zero,← Ex_sub]
  change Ex p σ (fun τ => ind (pos1 τ i) - ind (neg1 τ i)) = 0 ↔ _
  simp_rw [row1_diff]
  rw [Ex_sub,Ex_wsum]
  exact sub_eq_zero

/-- Sufficient capacity for a single tagged register to hold both a nonnegative
vector and its signed Walsh transform. -/
theorem bank_capacity (x : A h → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∑ i, |∑ j, Wr i j * x j| ≤ (2 ^ h : ℝ) * ∑ j, x j := by
  calc
    _ ≤ ∑ i : A h, ∑ j, |Wr i j * x j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [abs_mul,abs_of_nonneg (hx _)]
      have hw (i j : A h) : |Wr i j| = 1 := by unfold Wr; split_ifs <;> norm_num
      simp only [hw,one_mul,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool]
      norm_cast

/-- A single address/tag register can realize any integral histogram of
X, Y+ and Y- that fits into the list of trials. The circuit's existing
shared decoder and parity gates extend the register without changing scale. -/
theorem bank_histogram (s : ℕ) (n : Fin 3 × A h → ℕ)
    (hn : ∑ k, n k ≤ s) :
    ∃ σ : Fin s → WV h → Bool, (∀ k, Signal.Sat3 circuit.lit (σ k)) ∧
      (∀ i, (univ.filter fun k => tX (σ k) && D (σ k) i).card = n (0,i)) ∧
      (∀ i, (univ.filter fun k => tYp (σ k) && D (σ k) i).card = n (1,i)) ∧
      (∀ i, (univ.filter fun k => tYm (σ k) && D (σ k) i).card = n (2,i)) := by
  classical
  obtain ⟨f,hf⟩ := exists_partial_histogram s n hn
  let tag : Option (Fin 3 × A h) → Fin 7
    | none => 6
    | some (k,_) => Fin.castLE (by decide) k
  let addr : Option (Fin 3 × A h) → A h
    | none => a0
    | some (_,i) => i
  let σ := fun k => val (τ0 (tag (f k)) (addr (f k)))
  refine ⟨σ,fun k => sat_val _,?_,?_,?_⟩
  · intro i
    have he : (univ.filter fun k => tX (σ k) && D (σ k) i) =
        (univ.filter fun k => f k = some (0,i)) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change ((tX (τ0 (tag (f k)) (addr (f k))) && D (τ0 (tag (f k)) (addr (f k))) i) = true) ↔ _
      rw [tX_τ0,D_eq,adr_τ0]
      cases hf' : f k with
      | none => simp [tag]
      | some u =>
        obtain ⟨j,a⟩ := u
        fin_cases j <;> simp [tag,addr]
    rw [he,hf]
  · intro i
    have he : (univ.filter fun k => tYp (σ k) && D (σ k) i) =
        (univ.filter fun k => f k = some (1,i)) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change ((tYp (τ0 (tag (f k)) (addr (f k))) && D (τ0 (tag (f k)) (addr (f k))) i) = true) ↔ _
      rw [tYp_τ0,D_eq,adr_τ0]
      cases hf' : f k with
      | none => simp [tag]
      | some u =>
        obtain ⟨j,a⟩ := u
        fin_cases j <;> simp [tag,addr]
    rw [he,hf]
  · intro i
    have he : (univ.filter fun k => tYm (σ k) && D (σ k) i) =
        (univ.filter fun k => f k = some (2,i)) := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      change ((tYm (τ0 (tag (f k)) (addr (f k))) && D (τ0 (tag (f k)) (addr (f k))) i) = true) ↔ _
      rw [tYm_τ0,D_eq,adr_τ0]
      cases hf' : f k with
      | none => simp [tag]
      | some u =>
        obtain ⟨j,a⟩ := u
        fin_cases j <;> simp [tag,addr]
    rw [he,hf]

/-- Every integral nonnegative vector of address counts that fits together
with its signed transform is realized by a list of satisfying circuit trials. -/
theorem bank_realize (s : ℕ) (x : A h → ℕ) (hc : (2 ^ h + 1) * ∑ i, x i ≤ s) :
    ∃ σ : Fin s → WV h → Bool, (∀ k, Signal.Sat3 circuit.lit (σ k)) ∧
      (∀ i, (univ.filter fun k => tX (σ k) && D (σ k) i).card = x i) ∧
      (∀ i, (univ.filter fun k => σ k (.row1 i 2)).card =
        (univ.filter fun k => σ k (.row1 i 5)).card) ∧
      ∀ i, ((univ.filter fun k => σ k (.row2 i 2)).card : ℤ) -
        (univ.filter fun k => σ k (.row2 i 5)).card = (2 ^ h : ℕ) * x i := by
  classical
  let w (i j : A h) : ℤ := if (cntA i j).bodd then -1 else 1
  let y (i : A h) : ℤ := ∑ j, w i j * (x j : ℤ)
  let n (v : Fin 3 × A h) : ℕ := if v.1 = 0 then x v.2 else
    if v.1 = 1 then (y v.2).toNat else (-y v.2).toNat
  have hy (i : A h) : (y i : ℝ) = ∑ j, Wr i j * (x j : ℝ) := by
    unfold y
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    unfold w Wr
    split_ifs <;> norm_num
  have hsign (i : A h) : ((y i).toNat : ℝ) - ((-y i).toNat : ℝ) = y i := by
    by_cases hh : 0 ≤ y i
    · have hh' : -y i ≤ 0 := by omega
      rw [Int.toNat_eq_zero.mpr hh']
      rw [Nat.cast_zero,sub_zero]
      exact_mod_cast (Int.toNat_of_nonneg hh)
    · have hh' : 0 ≤ -y i := by omega
      rw [Int.toNat_eq_zero.mpr (by omega : y i ≤ 0)]
      have he : ((-y i).toNat : ℝ) = ((-y i : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hh'
      rw [he]
      push_cast
      ring
  have habs (i : A h) : ((y i).toNat : ℝ) + ((-y i).toNat : ℝ) = |(y i : ℝ)| := by
    by_cases hh : 0 ≤ y i
    · rw [Int.toNat_eq_zero.mpr (by omega : -y i ≤ 0), Nat.cast_zero,add_zero,abs_of_nonneg (by exact_mod_cast hh)]
      exact_mod_cast Int.toNat_of_nonneg hh
    · have hh' : 0 ≤ -y i := by omega
      rw [Int.toNat_eq_zero.mpr (by omega : y i ≤ 0), Nat.cast_zero,zero_add,
        abs_of_nonpos (by exact_mod_cast (by omega : y i ≤ 0))]
      have he : ((-y i).toNat : ℝ) = ((-y i : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hh'
      simpa using he
  have hn : ∑ v, n v ≤ s := by
    have hN : (∑ v, n v : ℝ) = (∑ i, (x i : ℝ)) + ∑ i, |(y i : ℝ)| := by
      rw [Fintype.sum_prod_type,Fin.sum_univ_three]
      simp [n,← Finset.sum_add_distrib,habs,add_assoc]
    have hcap := bank_capacity (fun i => (x i : ℝ)) (fun i => by positivity)
    simp_rw [← hy] at hcap
    have hcR : ((2 ^ h : ℕ) : ℝ) * ∑ i, (x i : ℝ) + ∑ i, (x i : ℝ) ≤ s := by
      exact_mod_cast (by simpa [Nat.add_mul] using hc)
    have hR : (∑ v, (n v : ℝ)) ≤ s := by
      rw [hN]
      push_cast at hcR
      linarith
    exact_mod_cast hR
  obtain ⟨σ,hs,hx,hp,hm⟩ := bank_histogram s n hn
  have hv : ∀ k : Fin s, (1 : ℝ) ≠ 0 → σ k = val (σ k) := fun k _ => eq_val (hs k)
  have hcount (b : Fin s → Bool) : (∑ k, ind (b k)) =
      ((univ.filter fun k => b k).card : ℝ) := by
    simp [ind, Finset.sum_boole]
  have hX (i : A h) : Ex (fun _ : Fin s => 1) σ (fun τ => xRead τ i) = x i := by
    unfold Ex xRead
    simp only [one_mul]
    rw [hcount,hx]
    simp [n]
  have hY (i : A h) : Ex (fun _ : Fin s => 1) σ (fun τ => yRead τ i) = y i := by
    unfold yRead
    rw [Ex_sub]
    unfold Ex
    simp only [one_mul]
    rw [hcount,hcount,hp,hm]
    simpa [n] using hsign i
  have he (i : A h) : Ex (fun _ : Fin s => 1) σ (fun τ => ind (τ (.row1 i 2))) =
      Ex (fun _ : Fin s => 1) σ (fun τ => ind (τ (.row1 i 5))) := by
    apply (bank_first_iff _ _ hv i).2
    simp_rw [hX,hY,hy]
  refine ⟨σ,hs,fun i => by simpa [n] using hx i,fun i => ?_,fun i => ?_⟩
  · have hh := he i
    unfold Ex at hh
    simp only [one_mul] at hh
    rw [hcount,hcount] at hh
    exact_mod_cast hh
  · have hh := bank_sound (fun _ : Fin s => 1) σ hv he i
    rw [hX] at hh
    unfold Ex at hh
    simp only [one_mul] at hh
    rw [hcount,hcount] at hh
    exact_mod_cast hh

/-- Each X-address count is already an output of the old circuit. -/
noncomputable def xGate (i : Fin (2 ^ h)) : WV h :=
  if hi : i.val = 0 then .obs else .row2 (enum ⟨i.val-1,by omega⟩) 6

theorem xGate_val (τ : WV h → Bool) (i : Fin (2 ^ h)) :
    ind (val τ (xGate i)) = xRead τ (enum i) := by
  unfold xGate
  split_ifs with hi
  · have he : i = 0 := Fin.ext hi
    subst i
    rfl
  · have hn : i.val - 1 + 1 < 2 ^ h := by omega
    change ind (NV τ (enum ⟨i.val-1,by omega⟩)) = _
    rw [NV, nxt_enum _ hn]
    have he : (⟨i.val-1+1,hn⟩ : Fin (2^h)) = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    rw [he]
    rfl

end FracDenom.WalshCircuit
