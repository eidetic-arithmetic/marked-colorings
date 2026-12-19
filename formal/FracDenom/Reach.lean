/-
How far a fixed excess over an integer baseline buys every fold.
This is the inverse of the running maximum of the excess of the
minimum palette size. It makes no assumption about successive prices.
-/
import FracDenom.FoldBound

open SimpleGraph
namespace FracDenom
variable {V : Type} {G : SimpleGraph V} {b d e s t n m : ℕ}

theorem HasFold.zero (G : SimpleGraph V) (n : ℕ) : HasFold G 0 n :=
  ⟨Fin n,inferInstance,Fintype.card_fin _,⟨⟨fun _ => ∅,fun _ => rfl,fun _ _ _ => by simp⟩⟩⟩

theorem HasFold.add (h : HasFold G s n) (g : HasFold G t m) : HasFold G (s+t) (n+m) := by
  obtain ⟨A,i,rfl,⟨f⟩⟩ := h
  obtain ⟨B,j,rfl,⟨f'⟩⟩ := g
  exact ⟨_,inferInstance,Fintype.card_sum,⟨f.sum f'⟩⟩

theorem HasFold.pad (h : HasFold G s n) (hm : n ≤ m) : HasFold G s m := by
  simpa [Nat.add_sub_of_le hm] using h.add (HasFold.zero G (m-n))

theorem HasFold.mul (h : HasFold G s n) (k : ℕ) : HasFold G (k*s) (k*n) := by
  induction k with
  | zero => simp only [zero_mul]; exact zero _ _
  | succ k ih => rw [Nat.succ_mul,Nat.succ_mul]; exact ih.add h

theorem HasFold.extend (h : HasFold G s (b*s+d)) (k : HasFold G t (b*t+e)) :
    HasFold G (s+t) (b*(s+t)+(d+e)) := by
  rw [Nat.mul_add,add_add_add_comm]; exact h.add k

def Run (G : SimpleGraph V) (b d t : ℕ) := ∀ s ≤ t, HasFold G s (b*s+d)
noncomputable def reach (G : SimpleGraph V) (b d : ℕ) := sSup { t | Run G b d t }

theorem Run.zero (G : SimpleGraph V) (b d : ℕ) : Run G b d 0 := by
  intro s hs
  have : s = 0 := by omega
  subst s; exact HasFold.zero G _

theorem Run.add (hs : Run G b d s) (ht : Run G b e t) : Run G b (d+e) (s+t) := by
  intro k hk
  have h := (hs (min s k) (min_le_left ..)).extend (ht (k-min s k) (by omega))
  rwa [Nat.add_sub_of_le (min_le_right s k)] at h

variable [Fintype V] [DecidableEq V]

theorem HasFold.excess (h : HasFold G s (b*s+d)) :
    (fracChromaticNumber G - b) * s ≤ (d : ℝ) := by
  by_cases hp : 0 < s
  · have he := (le_div_iff₀ (by positivity : (0:ℝ) < s)).mp (h.ratio hp)
    push_cast at he
    linarith
  · simp [show s = 0 by omega]

namespace reach
variable (hp : (b : ℝ) < fracChromaticNumber G)
include hp

lemma bounded (d : ℕ) : BddAbove { t | Run G b d t } := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((d : ℝ) / (fracChromaticNumber G - b))
  refine ⟨n,fun s hs => ?_⟩
  have he := (le_div_iff₀' (sub_pos.mpr hp)).mpr
    ((show Run G b d s from hs) s le_rfl).excess
  exact_mod_cast (he.trans hn.le)

theorem all (d : ℕ) : Run G b d (reach G b d) :=
  Nat.sSup_mem (s := { t | Run G b d t }) ⟨0,Run.zero G b d⟩ (bounded hp d)

theorem iff : s ≤ reach G b d ↔ Run G b d s :=
  ⟨fun h k hk => all hp d k (hk.trans h),fun h => le_csSup (bounded hp d) h⟩

theorem fails (d : ℕ) : ¬ HasFold G (reach G b d + 1) (b*(reach G b d+1)+d) := by
  intro f
  refine Nat.not_succ_le_self (reach G b d) ((iff hp).mpr ?_)
  intro s hs
  rcases hs.eq_or_lt with h | h
  · exact h.symm ▸ f
  · exact all hp d _ (by omega)

theorem upper (d : ℕ) : (fracChromaticNumber G - b) * reach G b d ≤ (d : ℝ) :=
  (all hp d _ le_rfl).excess

theorem superadditive (d e : ℕ) : reach G b d + reach G b e ≤ reach G b (d+e) :=
  (iff hp).mpr ((all hp d).add (all hp e))

theorem lower (d : ℕ) : d * reach G b 1 ≤ reach G b d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (superadditive hp d 1)

/-- One spare suffices for the first order, so the first failure at
every budget needs exactly one further symbol. -/
theorem next (h : HasFold G 1 (b+1)) (d : ℕ) :
    LeastFold G (reach G b d + 1) (b * (reach G b d + 1) + d + 1) := by
  refine ⟨?_,fun n hn => le_of_not_gt fun he => fails hp d (hn.pad (by omega))⟩
  have h' : HasFold G 1 (b*1+1) := by simpa
  rw [add_assoc]
  exact (all hp d _ le_rfl).extend h'

end reach
end FracDenom
