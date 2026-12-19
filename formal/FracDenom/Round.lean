/-
Independent rounding of all variables of a real count solution. The original
variables use any requested rounding. Each private addition uses floor on the
left input and ceiling on the right, so its union is a rounding of the output.
-/
import FracDenom.Spare

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom

/-- Rounding to either neighboring integer. Integers are fixed. -/
def Near (x : ℝ) (n : ℕ) : Prop := (n : ℝ) < x + 1 ∧ x < (n : ℝ) + 1

namespace Near
variable {x y : ℝ} {n m s : ℕ}

lemma floor (hx : 0 ≤ x) : Near x ⌊x⌋₊ :=
  ⟨lt_add_of_le_of_pos (Nat.floor_le hx) zero_lt_one, Nat.lt_floor_add_one x⟩

lemma ceil (hx : 0 ≤ x) : Near x ⌈x⌉₊ :=
  ⟨Nat.ceil_lt_add_one hx, lt_add_of_le_of_pos (Nat.le_ceil x) zero_lt_one⟩

lemma iff (hx : 0 ≤ x) : Near x n ↔ n = ⌊x⌋₊ ∨ n = ⌈x⌉₊ := by
  constructor
  · rintro ⟨h,h'⟩
    by_cases hn : (n : ℝ) ≤ x
    · exact Or.inl (Nat.floor_eq_iff hx |>.2 ⟨hn,h'⟩).symm
    · right
      have he : ⌈x⌉₊ ≤ n := Nat.ceil_le.mpr (le_of_not_ge hn)
      have hu := Nat.le_ceil x
      have hl : (n : ℝ) < (⌈x⌉₊ : ℝ) + 1 := by linarith
      have : n < ⌈x⌉₊ + 1 := by exact_mod_cast hl
      omega
  · rintro (rfl|rfl)
    · exact floor hx
    · exact ceil hx

lemma nat (h : Near (m : ℝ) n) : n = m := by
  simpa using (iff (Nat.cast_nonneg m)).mp h

lemma band (h : Near x n) (hx : 0 ≤ x) : n ≤ ⌈x⌉₊ ∧ ⌈x⌉₊ ≤ n + 1 := by
  obtain ⟨hl,hu⟩ := h
  have h1 : (n : ℝ) < (⌈x⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil x]
  have h2 : (⌈x⌉₊ : ℝ) < (n : ℝ) + 1 + 1 := by linarith [Nat.ceil_lt_add_one hx]
  have : n < ⌈x⌉₊ + 1 := by exact_mod_cast h1
  have : ⌈x⌉₊ < n + 1 + 1 := by exact_mod_cast h2
  omega

lemma le (h : Near x n) (hx : 0 ≤ x) (hs : x ≤ (s : ℝ)) : n ≤ s :=
  (h.band hx).1.trans (Nat.ceil_le.mpr hs)

lemma add (hx : 0 ≤ x) (hy : 0 ≤ y) : Near (x+y) (⌊x⌋₊ + ⌈y⌉₊) := by
  unfold Near
  push_cast
  exact ⟨by linarith [Nat.floor_le hx,Nat.ceil_lt_add_one hy],
    by linarith [Nat.lt_floor_add_one x,Nat.le_ceil y]⟩
end Near

namespace Rounding
open SectorProg Direct
variable {U : Type} [Fintype U] [DecidableEq U] (P : Count.Prog U)
  (u : U → ℝ) (n : U → ℕ) {s : ℕ}

/-- All copies of one variable use its ceiling as the common target. -/
def wireVal : PW P → ℝ
  | .inl v => u v
  | .inr (.inl _) => 0
  | .inr (.inr (k,i)) =>
    u (![(P.adds.get k).1,(P.adds.get k).2.1,(P.adds.get k).2.2] i)

noncomputable def target (w : PW P) := ⌈wireVal P u w⌉₊

noncomputable def first (k : Fin P.adds.length) := ⌊u (P.adds.get k).1⌋₊
noncomputable def second (k : Fin P.adds.length) := ⌈u (P.adds.get k).2.1⌉₊

noncomputable def sample (t : Fin s) : PW P → Bool
  | .inl v => decide (t.val < n v)
  | .inr (.inl _) => false
  | .inr (.inr (k,i)) =>
    ![decide (t.val < first P u k),
      decide (first P u k ≤ t.val ∧ t.val < first P u k + second P u k),
      decide (t.val < first P u k + second P u k)] i

variable {P u n}
variable (h : P.Sol (s : ℝ) u) (hn : ∀ v, Near (u v) (n v))

include h in
lemma bounded (w : PW P) : 0 ≤ wireVal P u w ∧ wireVal P u w ≤ s := by
  rcases w with v | _ | ⟨k,i⟩
  · exact h.2 _
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · exact h.2 _

include h in
lemma target_eq (e : PE P) : target P u ((sys P).eqn e).1 = target P u ((sys P).eqn e).2 := by
  rcases e with i | ⟨k,i⟩
  · simp only [sys,target,wireVal,h.1.1 _ (List.get_mem P.eqs i)]
  · rfl

include h hn in
lemma ok (t : Fin s) : (sys P).Ok (sample P u n t) := by
  refine (ok_iff P _).mpr ⟨rfl,fun k => ?_,fun i => ?_,fun i => ?_⟩
  · exact add_trial t.val (a := first P u k) (b := second P u k) rfl
  · have hh := hn (P.fulls.get i)
    rw [h.1.2.2.1 _ (List.get_mem P.fulls i)] at hh
    simp only [sample,hh.nat,decide_eq_true_eq]; exact t.isLt
  · have hh := hn (P.zeros.get i)
    rw [h.1.2.2.2 _ (List.get_mem P.zeros i)] at hh
    have hz : n (P.zeros.get i) = 0 := Near.nat (by simpa using hh)
    simp only [sample,hz,decide_eq_false_iff_not]; omega

include h hn in
lemma original (v : U) : freq (s := s) (sample P u n) (wv v) = n v := by
  simp only [freq,sample,decide_eq_true_eq]
  exact card_initial ((hn v).le (h.2 v).1 (h.2 v).2)

include h hn in
lemma counts (w : PW P) : Near (wireVal P u w) (freq (s := s) (sample P u n) w) := by
  rcases w with v | _ | ⟨k,i⟩
  · rw [original h hn]; exact hn v
  · simp [wireVal,freq,sample,Near]
  · have ha := h.1.2.1 _ (List.get_mem P.adds k)
    have hadd : Near (u (P.adds.get k).2.2) (first P u k + second P u k) := by
      rw [← ha]
      exact Near.add (h.2 _).1 (h.2 _).1
    have hle := hadd.le (h.2 _).1 (h.2 _).2
    fin_cases i
    · have hc := card_initial (show first P u k ≤ s by omega)
      simpa [freq,sample,wireVal,hc] using (show Near (u (P.adds.get k).1) (first P u k) from
        Near.floor (h.2 _).1)
    · have hc := card_interval hle
      simpa [freq,sample,wireVal,hc] using (show Near (u (P.adds.get k).2.1) (second P u k) from
        Near.ceil (h.2 _).1)
    · have hc := card_initial hle
      simpa [freq,sample,wireVal,hc] using hadd

include h hn in
/-- Independent rounding of every variable, at a total cost of one symbol. -/
theorem one_spare : Occurs (graph4 (sys P)) (a4 (sys P))
    (fun v => b4 (sys P) (wv v)) s (3*s+1) n := by
  have hband (w) := (counts h hn w).band (bounded h w).1
  obtain ⟨Ω,i,j,f,hf,he⟩ := repair (sys P) (sample P u n) (target P u) 1
    (ok h hn) (target_eq h) (fun w => Nat.ceil_le.mpr (bounded h w).2)
    (fun w => (hband w).1) (fun w => (hband w).2)
  exact ⟨Ω,i,j,f,hf,fun v => (he (wv v)).trans (original h hn v)⟩

end Rounding
end FracDenom
