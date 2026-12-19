/-
How many choices survive the incoming cap and the forbidden ball,
and what proportion can still miss any one cut?
-/
import FracDenom.GirthLoad

open Finset SimpleGraph Classical
namespace FracDenom.Girth

variable {P : Type} [Fintype P] {p n g r m : ℕ}
    {v : State P n} {s : Finset (Request P n p)}

theorem Ready.full (h : Ready g s v) (hp : 0 < p) (hn : n = 8*p*r) :
    (univ.filter (fun x => cap p ≤ v.load x)).card ≤ r := by
  let S := univ.filter (fun x => cap p ≤ v.load x)
  apply Nat.le_of_mul_le_mul_right _ (cap_pos hp)
  calc
    _ = ∑ _ ∈ S, cap p := by simp [S]
    _ ≤ ∑ x ∈ S, v.load x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x, v.load x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ p^2*n*quota p := (Nat.le_add_right ..).trans h.used
    _ = _ := by rw [hn]; unfold cap; ring

theorem Ready.exclude (h : Ready g s v) (hp : 0 < p) (hn : n = 8*p*r)
    {S : Finset (Point P n)} (hS : S.card ≤ r) (t : Request P n p) :
    ∃ B : Finset (Fin n), n ≤ B.card + 2*r ∧ ∀ b ∈ B,
      v.load (target t b) < cap p ∧ target t b ∉ S := by
  let F := univ.filter (fun x => cap p ≤ v.load x) ∪ S
  have hc : F.card ≤ 2*r := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add (h.full hp hn) hS)
  let A := univ.filter (fun b => target t b ∈ F)
  have ha : A.card ≤ 2*r := by
    refine le_trans ?_ hc
    apply card_le_card_of_injOn (target t)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  refine ⟨univ \ A,?_,?_⟩
  · have he := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ,Fintype.card_fin] at he
    omega
  · intro b hb
    have ht : target t b ∉ F := fun he => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    refine ⟨lt_of_not_ge fun h => ht (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))),?_⟩
    exact fun he => ht (mem_union_right _ he)

theorem Ready.options (h : Ready g s v) (hp : 0 < p) (hn : n = 8*p*r)
    (hr : (limit p + 1)^g ≤ r) (t : Request P n p) :
    ∃ B : Finset (Fin n), n ≤ B.card + 2*r ∧ ∀ b ∈ B,
      v.load (target t b) < cap p ∧ Far v.G g (source t) (target t b) := by
  obtain ⟨S,hS,hf⟩ := small_ball h.degree g (source t)
  obtain ⟨B,hb,hv⟩ := h.exclude hp hn (hS.trans hr) t
  exact ⟨B,hb,fun b he => ⟨(hv b he).1, fun w => (Nat.le_succ _).trans (hf _ (hv b he).2 w)⟩⟩

theorem menu_bound (hp : 0 < p) (hn : n = 8*p*r) (hr : 0 < r)
    {b u : ℕ} (hb : n ≤ b + 2*r) (hu : u ≤ 2*p*m) (hl : n ≤ 2*p*(n-u)) :
    (u:ℝ) ≤ b * miss p n m := by
  have hn' : 0 < n := by rw [hn]; positivity
  have hh : 8*r ≤ n := by rw [hn]; gcongr; exact Nat.le_mul_of_pos_right _ hp
  have he : 4*r ≤ n-u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by positivity)
    exact le_trans (by rw [hn]; exact le_of_eq (by ring) : 2*p*(4*r) ≤ n) hl
  unfold miss
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have hs : (n:ℝ) ≤ b*2 := by exact_mod_cast (show n ≤ b*2 by omega)
    have ht : (u:ℝ) ≤ 2*p*m := by exact_mod_cast hu
    rw [← mul_assoc, ← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact (mul_le_mul ht hs (by positivity) (by positivity)).trans_eq (by ring)
  · have hs : (n:ℝ) ≤ b + 2*r := by exact_mod_cast hb
    have ht : (u:ℝ) + 4*r ≤ n := by exact_mod_cast (show u + 4*r ≤ n by omega)
    have hx : (n:ℝ) = 8*p*r := by exact_mod_cast hn
    have hy : (1:ℝ) ≤ p := by exact_mod_cast hp
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one,le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*(p:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*(p:ℝ)-1 by linarith)]

end FracDenom.Girth
