/-
Taking the minimum gives the transformed price at every
positive odd length, with no lower bound depending on n.
-/
import FracDenom.StretchEnvelope

open Finset
namespace FracDenom.Stretch.Clique

variable {n i t : ℕ} {x : ℝ}

noncomputable def value (n t i : ℕ) := height n t i / coeff n i

theorem coeff_pos (hi : 0 < i) (hu : i+1 < n) : 0 < coeff n i := by
  have h : (i:ℝ)+1 < n := by exact_mod_cast hu
  exact mul_pos (by positivity) (by linarith)

theorem tests_iff : Tests n t x ↔ ∀ i : ℕ, 0 < i → i+1 < n → x ≤ value n t i := by
  have h (i) (hi : 0 < i) (hu : i+1 < n) :
      x ≤ value n t i ↔ coeff n i*x ≤ height n t i := by
    rw [value,le_div_iff₀ (coeff_pos hi hu),mul_comm]
  exact ⟨fun e i hi hu => (h i hi hu).mpr (e _ hi hu),
    fun e i hi hu => (h i hi hu).mp (e _ hi hu)⟩

theorem integral (ht : Odd t) (hi : 0 < i) (hu : i+1 < n) :
    ∃ k d : ℕ, 0 < d ∧ 2*(k:ℝ)+d = value n t i * d := by
  let v := 2*i*(n-1-i)
  let a := n*((n-1)*(t-1)+2*i)
  have hv : 0 < v := Nat.mul_pos (by positivity) (by omega)
  have hv' : (v:ℝ) = coeff n i := by
    unfold v coeff
    rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast; rfl
  have ha : (a:ℝ) = height n t i := by
    unfold a height
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_sub ht.pos]
    push_cast; rfl
  have he : v ≤ a := by
    refine le_trans (Nat.mul_le_mul_left (2*i) (show n-1-i ≤ n by omega)) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left n (Nat.le_add_left ..)
  refine ⟨a-v,2*v,by positivity,?_⟩
  rw [Nat.cast_sub he,Nat.cast_mul 2,Nat.cast_ofNat,value,← ha,← hv']
  field_simp
  ring

theorem formula (hn : 3 ≤ n) (ht : Odd t) :
    IsLeast {x : ℝ | ∃ i : ℕ, 0 < i ∧ i+1 < n ∧ x = value n t i} (price n t) := by
  let S := (range n).filter (fun i => 0 < i ∧ i+1 < n)
  have hs (i) : i ∈ S ↔ 0 < i ∧ i+1 < n := by simp [S]; omega
  have hh : S.Nonempty := ⟨1,(hs _).mpr (by omega)⟩
  obtain ⟨i,hi,hle⟩ := exists_min_image S (value n t) hh
  obtain ⟨hl,hu⟩ := (hs i).mp hi
  have hb := tests_iff.mp (necessary hn ht)
  refine ⟨⟨i,hl,hu,le_antisymm (hb i hl hu) ?_⟩,?_⟩
  · obtain ⟨k,d,hd,he⟩ := integral ht hl hu
    exact sufficient hn ht hd he (tests_iff.mpr fun j hj hj' => hle j ((hs j).mpr ⟨hj,hj'⟩))
  rintro _ ⟨j,hj,hj',rfl⟩
  exact hb j hj hj'

theorem iff_bound (hn : 3 ≤ n) (ht : Odd t) :
    x ≤ price n t ↔ Tests n t x := by
  rw [tests_iff]
  refine ⟨fun hx i hi hu => hx.trans ((tests_iff.mp (necessary hn ht)) i hi hu),?_⟩
  intro h
  obtain ⟨i,hi,hu,he⟩ := (formula hn ht).1
  rw [he]; exact h i hi hu

end FracDenom.Stretch.Clique
