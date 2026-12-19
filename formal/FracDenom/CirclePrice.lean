/-
The price at every physical fold. All off-grid prices are exactly the
universal lower bound when the input can use a single spare symbol.
-/
import FracDenom.CircleAlign
import FracDenom.FoldPrice

open SimpleGraph
namespace FracDenom.Rings

def roundUp (p k s : ℕ) := (p*s+(k-1))/k

variable {p k s t n r : ℕ}

lemma rounded (hk : 0 < k) : roundUp p k s ≤ n ↔ p*s ≤ k*n := by
  rw [roundUp,Nat.div_le_iff_le_mul hk,mul_comm k n]
  omega

lemma rounded_add (hk : 0 < k) (p t r : ℕ) :
    roundUp p k (k*t+r) = p*t + roundUp p k r := by
  unfold roundUp
  rw [show p*(k*t+r)+(k-1) = (p*r+(k-1))+k*(p*t) by ring,
    Nat.add_mul_div_left _ _ hk,add_comm]

lemma rounded_mul (hk : 0 < k) (p t : ℕ) :
    roundUp p k (k*t) = p*t := by
  have he : roundUp p k 0 = 0 := Nat.eq_zero_of_le_zero ((rounded hk).mpr (by simp))
  simpa only [add_zero,he] using rounded_add hk p t 0

variable (h : Ratio p k)
include h

lemma rounded_small (hr : r < k) : roundUp p k r < p := by
  have hl := Nat.mul_le_mul_left p (show r+1 ≤ k from hr)
  rw [Nat.mul_succ] at hl
  rw [roundUp,Nat.div_lt_iff_lt_mul h.den]
  have := h.lt
  omega

lemma rounded_pos (hr : 0 < r) : 0 < roundUp p k r := by
  have hp : 0 < p := h.den.trans h.lt
  exact lt_of_not_ge fun hh => by
    have := (rounded h.den).mp hh
    rw [mul_zero] at this
    exact (Nat.mul_pos hp hr).not_ge this

variable {V : Type} {F : SimpleGraph V} [NeZero p]

theorem grid (hc : F.Connected) :
    HasFold (graph p k F) (k*t) (p*t) ↔ HasFold F t (3*t) := by
  refine ⟨tight_restrict h hc,fun ht => ?_⟩
  simpa using has_lift h (a := 0) (r := 0) (h.den.trans h.lt) (by simp)
    (show HasFold F t (3*t+spare 0) by simpa [spare])

theorem grid_spare (ht : HasFold F t (3*t+1)) :
    HasFold (graph p k F) (k*t) (p*t+1) := by
  simpa using has_lift h (a := 1) (r := 0) (by have := h.three; omega) (by simp) ht

theorem between (hd : ¬ k ∣ s) (ht : HasFold F (s/k) (3*(s/k)+1)) :
    HasFold (graph p k F) s (roundUp p k s) := by
  have hl : 0 < s%k := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)
  have ha := rounded_small h (Nat.mod_lt s h.den)
  have he : spare (roundUp p k (s%k)) = 1 := by simp [spare,(rounded_pos h hl).ne']
  have hh := has_lift h ha ((rounded h.den).mp le_rfl)
    (show HasFold F (s/k) (3*(s/k)+spare (roundUp p k (s%k))) by rwa [he])
  rwa [← rounded_add h.den,Nat.div_add_mod] at hh

variable [Fintype V]

theorem floor_price (hv : Nonempty V) (F : SimpleGraph V) (s : ℕ) :
    roundUp p k s ≤ foldPrice (graph p k F) s :=
  (rounded h.den).mpr (graph_lower h hv (foldPrice.has _ _))

theorem grid_iff (hc : F.Connected) (t : ℕ) :
    foldPrice (graph p k F) (k*t) = p*t ↔ foldPrice F t ≤ 3*t := by
  rw [foldPrice.le,← grid h hc,← foldPrice.le]
  have hh := floor_price h hc.nonempty F (k*t)
  rw [rounded_mul h.den] at hh
  exact ⟨Eq.le,fun hl => le_antisymm hl hh⟩

theorem price (hc : F.Connected) (hb : ∀ t, foldPrice F t ≤ 3*t+1) (s : ℕ) :
    foldPrice (graph p k F) s =
      roundUp p k s + if k ∣ s ∧ 3*(s/k) < foldPrice F (s/k) then 1 else 0 := by
  have hl := floor_price h hc.nonempty F s
  by_cases hd : k ∣ s
  · obtain ⟨t,rfl⟩ := hd
    have h1 := grid_iff h hc t
    have h2 := (grid_spare h ((foldPrice.le).mp (hb t))).bound
    rw [rounded_mul h.den] at hl
    rw [rounded_mul h.den,Nat.mul_div_cancel_left _ h.den]
    simp only [dvd_mul_right,true_and]
    split <;> omega
  · simp only [hd,false_and,ite_false,add_zero]
    exact le_antisymm (between h hd (foldPrice.le.mp (hb _))).bound hl

variable [DecidableEq V]

theorem fractional_lower (hv : Nonempty V) (F : SimpleGraph V) :
    (p : ℝ)/k ≤ fracChromaticNumber (graph p k F) := by
  obtain ⟨q,hq,⟨n,hn,he⟩,-⟩ := small_tight_fold (graph p k F)
  have hk : (0:ℝ) < k := by exact_mod_cast h.den
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh : (p:ℝ)*q ≤ k*n := by exact_mod_cast graph_lower h hv hn
  rw [he] at hh
  rw [div_le_iff₀ hk]
  apply le_of_mul_le_mul_right _ hq'
  linarith

theorem fractional (hc : F.Connected) (ht : 0 < t) (hf : HasFold F t (3*t)) :
    fracChromaticNumber (graph p k F) = (p:ℝ)/k := by
  apply le_antisymm _ (fractional_lower h hc.nonempty F)
  have he := ((grid h hc).mpr hf).ratio (Nat.mul_pos h.den ht)
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ ht'.ne'] at he
  exact he

end FracDenom.Rings
