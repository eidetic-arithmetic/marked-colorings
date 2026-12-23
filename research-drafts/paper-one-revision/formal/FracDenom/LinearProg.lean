/-
A count program of linear size for `A x ≤ c`.

Each inequality is written as an equality of two sums of nonnegative terms, one of them a
slack.  Each sum is evaluated by a chain of binary ripple adders, and the two binary results are
compared with signed carries.  Every relation is an equality between two sums of four counts,
so the arrays of `Count.sumEq` have constant size and the program has size
`O(m + |R| (m + 1) L)`, where Paper I needed a factor `(m + 1)^2`.

Completeness adds in each of the `s` trials separately: a digit variable counts the trials in
which the digit is one, and a carry variable the trials in which the adder carries.
-/
import FracDenom.Binary

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.Count

/-! ### Systems of four-term equations -/

section Eq4

variable {B G : Type} [Fintype B] [DecidableEq B] [Fintype G] [DecidableEq G]
  (l r : G → Fin 4 → B) (one : B) (Z : B → Prop) [DecidablePred Z]

/-- Variables: the given ones and one constant array per equation. -/
abbrev EV (B G : Type) := B ⊕ (G × (Fin 4 × Fin 4 × Fin 3))

/-- The array of one equation. -/
def ιe (g : G) : GV B 3 3 → EV B G
  | Sum.inl b => Sum.inl b
  | Sum.inr c => Sum.inr (g, c)

/-- The program of a system of four-term equations. -/
noncomputable def eqProg : Prog (EV B G) :=
  Prog.join (⟨[], [], [Sum.inl one], (univ.filter Z).toList.map Sum.inl⟩ ::
    (univ : Finset G).toList.map fun g => (sumEq (l g) (r g)).map (ιe g))

theorem eqProg_sound {K : Type} [AddCommMonoid K] {s : K} {u : EV B G → K}
    (h : (eqProg l r one Z).Holds s u) :
    u (Sum.inl one) = s ∧ (∀ b, Z b → u (Sum.inl b) = 0) ∧
      ∀ g, ∑ i, u (Sum.inl (l g i)) = ∑ i, u (Sum.inl (r g i)) := by
  rw [eqProg, Prog.holds_join] at h
  have h0 := h _ (List.mem_cons_self ..)
  refine ⟨h0.2.2.1 _ (by simp), fun b hb => h0.2.2.2 _ (List.mem_map_of_mem (by simpa using hb)),
    fun g => ?_⟩
  have hg := h _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨g, by simp, rfl⟩))
  rw [Prog.holds_map] at hg
  exact sumEq_sound hg

theorem eqProg_complete {s : ℕ} (w : B → ℕ) (hw : ∀ b, w b ≤ s) (h1 : w one = s)
    (h0 : ∀ b, Z b → w b = 0) (he : ∀ g, ∑ i, w (l g i) = ∑ i, w (r g i)) :
    ∃ u : EV B G → ℕ, (eqProg l r one Z).Sol s u ∧ ∀ b, u (Sum.inl b) = w b := by
  choose a ha hab using fun g => sumEq_complete (s := s) (f := l g) (g := r g) w hw (he g)
  let u : EV B G → ℕ := fun x => match x with
    | Sum.inl b => w b
    | Sum.inr (g, c) => a g (Sum.inr c)
  have hu : ∀ g, u ∘ ιe g = a g := by
    intro g; funext x
    rcases x with b | c
    · exact (hab g b).symm
    · rfl
  refine ⟨u, ⟨?_, fun x => ⟨Nat.zero_le _, ?_⟩⟩, fun b => rfl⟩
  · rw [eqProg, Prog.holds_join]
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · refine ⟨by simp, by simp, ?_, ?_⟩
      · intro v hv
        rw [List.mem_singleton.1 hv]; exact h1
      · intro v hv
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
        exact h0 b (by simpa using hb)
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hP
      rw [Prog.holds_map, hu]; exact (ha g).1
  · rcases x with b | ⟨g, c⟩
    · exact hw b
    · exact ((ha g).2 _).2

lemma len_join_map {γ V α : Type} (f : Prog V → List α) (L : List γ) (F : γ → Prog V) (n : ℕ)
    (h : ∀ g, (f (F g)).length = n) : ((L.map F).flatMap f).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, h, ih]; ring

lemma eqProg_sizes : (eqProg l r one Z).eqs.length = 16 * Fintype.card G ∧
    (eqProg l r one Z).adds.length = 24 * Fintype.card G ∧
    (eqProg l r one Z).fulls.length = 1 ∧
    (eqProg l r one Z).zeros.length ≤ Fintype.card B := by
  have hc : (univ : Finset G).toList.length = Fintype.card G := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := len_join_map Prog.eqs (univ : Finset G).toList
      (fun g => (sumEq (l g) (r g)).map (ιe g)) 16 (fun g => by simp [Prog.map, sumEq])
    simp only [eqProg, Prog.join, List.flatMap_cons, List.nil_append, this, hc]; ring
  · have := len_join_map Prog.adds (univ : Finset G).toList
      (fun g => (sumEq (l g) (r g)).map (ιe g)) 24 (fun g => by
        simp [Prog.map, sumEq, List.length_flatMap])
    simp only [eqProg, Prog.join, List.flatMap_cons, List.nil_append, this, hc]; ring
  · have := len_join_map Prog.fulls (univ : Finset G).toList
      (fun g => (sumEq (l g) (r g)).map (ιe g)) 0 (fun g => by simp [Prog.map, sumEq])
    simp only [eqProg, Prog.join, List.flatMap_cons, List.length_append, this]; simp
  · have := len_join_map Prog.zeros (univ : Finset G).toList
      (fun g => (sumEq (l g) (r g)).map (ιe g)) 0 (fun g => by simp [Prog.map, sumEq])
    simp only [eqProg, Prog.join, List.flatMap_cons, List.length_append, this, List.length_map,
      Finset.length_toList, mul_zero, add_zero]
    exact Finset.card_filter_le _ _

end Eq4

/-! ### One adder -/

/-- The carry into position `j` when `a` and `b` are added in binary. -/
def car (a b j : ℕ) : ℕ := (a % 2 ^ j + b % 2 ^ j) / 2 ^ j

/-- Digit `j`. -/
def dig (a j : ℕ) : ℕ := a / 2 ^ j % 2

lemma dig_le (a j : ℕ) : dig a j ≤ 1 := by unfold dig; omega

lemma car_le (a b j : ℕ) : car a b j ≤ 1 := by
  unfold car
  have hp : 0 < 2 ^ j := by positivity
  have h1 := Nat.mod_lt a hp
  have h2 := Nat.mod_lt b hp
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hp]; omega

lemma car_zero (a b : ℕ) : car a b 0 = 0 := by simp [car, Nat.mod_one]

lemma car_top {a b L : ℕ} (h : a + b < 2 ^ L) : car a b L = 0 := by
  unfold car
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt h]

lemma full_adder (a b j : ℕ) :
    dig a j + dig b j + car a b j = dig (a + b) j + 2 * car a b (j + 1) := by
  have hp : 0 < 2 ^ j := by positivity
  have ea := Nat.mod_mul (a := 2 ^ j) (b := 2) (x := a)
  have eb := Nat.mod_mul (a := 2 ^ j) (b := 2) (x := b)
  have hab : (a + b) / 2 ^ j = a / 2 ^ j + b / 2 ^ j + car a b j := by
    unfold car
    have h1 := Nat.div_add_mod a (2 ^ j)
    have h2 := Nat.div_add_mod b (2 ^ j)
    have : a + b = (a % 2 ^ j + b % 2 ^ j) + 2 ^ j * (a / 2 ^ j + b / 2 ^ j) := by
      rw [mul_add]; omega
    conv_lhs => rw [this]
    rw [Nat.add_mul_div_left _ _ hp]; ring
  have hc : car a b (j + 1) = (dig a j + dig b j + car a b j) / 2 := by
    have : a % 2 ^ (j + 1) + b % 2 ^ (j + 1) =
        (a % 2 ^ j + b % 2 ^ j) + 2 ^ j * (dig a j + dig b j) := by
      rw [pow_succ, ea, eb]; unfold dig; ring
    unfold car
    rw [this, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, add_comm]
  have hd : dig (a + b) j = (dig a j + dig b j + car a b j) % 2 := by
    conv_lhs => unfold dig
    rw [hab]; unfold dig; omega
  rw [hc, hd]; omega

lemma sum_dig {a L : ℕ} (h : a < 2 ^ L) : ∑ j ∈ range L, 2 ^ j * dig a j = a :=
  Carry.sum_digits L a h

/-- Telescoping a chain of adders (and the final comparison). -/
lemma telescope {K : Type} [CommRing K] (p d q p' : ℕ → K) (L : ℕ) (h0 : q 0 = 0)
    (hL : q L = 0) (h : ∀ j < L, p j + d j + q j = p' j + 2 * q (j + 1)) :
    ∑ j ∈ range L, 2 ^ j * p' j = ∑ j ∈ range L, 2 ^ j * p j + ∑ j ∈ range L, 2 ^ j * d j := by
  have key : ∀ n ≤ L, ∑ j ∈ range n, 2 ^ j * p' j + 2 ^ n * q n =
      ∑ j ∈ range n, 2 ^ j * p j + ∑ j ∈ range n, 2 ^ j * d j := by
    intro n
    induction n with
    | zero => intro _; simp [h0]
    | succ n ih =>
      intro hn
      have e := h n (by omega)
      have i := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
      linear_combination i - 2 ^ n * e
  have := key L le_rfl
  rwa [hL, mul_zero, add_zero] at this

end FracDenom.Count
