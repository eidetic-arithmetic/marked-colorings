/-
Adding columns of bits with a linear number of full adders.

The input is a list of variables for every binary position.  Positions are treated from the
lowest up.  Within a position the variables are added two at a time to a running digit, by the
relation `x + y + d' = d + 2 e`, and the carries `e` join the list of the next position.  A list
of length `k` uses `k / 2` adders and passes on `k / 2` carries, so `n` inputs use at most `2 n`
adders altogether.  The schedule depends only on the lengths of the lists.

A network is a system of four-term equations.  It is sound in every commutative semiring, and
complete for bits, that is, in one trial.
-/
import FracDenom.LinearProg

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom.CarrySave

/-- An equation between two sums of four variables. -/
abbrev Eq4 (B : Type) := (Fin 4 → B) × (Fin 4 → B)

/-- The equation holds. -/
def Ok {B K : Type} [AddCommMonoid K] (u : B → K) (q : Eq4 B) : Prop :=
  ∑ i, u (q.1 i) = ∑ i, u (q.2 i)

/-- Rename variables. -/
def ren {B B' : Type} (f : B → B') (q : Eq4 B) : Eq4 B' := (f ∘ q.1, f ∘ q.2)

lemma ok_ren {B B' K : Type} [AddCommMonoid K] (f : B → B') (u : B' → K) (q : Eq4 B) :
    Ok u (ren f q) ↔ Ok (u ∘ f) q := Iff.rfl

/-- The sum of a list of variables. -/
def ls {B K : Type} [AddCommMonoid K] (u : B → K) (L : List B) : K := (L.map u).sum

section lists
variable {B B' K : Type} [AddCommMonoid K] (u : B → K)
@[simp] lemma ls_nil : ls u [] = 0 := rfl
@[simp] lemma ls_cons (x : B) (L : List B) : ls u (x :: L) = u x + ls u L := by simp [ls]
@[simp] lemma ls_append (L L' : List B) : ls u (L ++ L') = ls u L + ls u L' := by simp [ls]
@[simp] lemma ls_map (f : B' → B) (L : List B') : ls u (L.map f) = ls (u ∘ f) L := by simp [ls]
end lists

/-- The adder equation `x + y + d' = d + 2 e`. -/
def adder {B : Type} (z x y d' d e : B) : Eq4 B := (![x, y, d', z], ![d, e, e, z])

lemma ok_adder {B K : Type} [AddCommMonoid K] {u : B → K} {z x y d' d e : B} (hz : u z = 0) :
    Ok u (adder z x y d' d e) ↔ u x + u y + u d' = u d + u e + u e := by
  simp [Ok, adder, Fin.sum_univ_four, hz]

/-- **One position.** -/
theorem column {X : Type} (z : X) : ∀ (n : ℕ) (L : List X), L.length ≤ n →
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Q : List (Eq4 (X ⊕ A))) (d : X ⊕ A)
      (E : List (X ⊕ A)), Fintype.card A = 2 * (L.length / 2) ∧ Q.length = L.length / 2 ∧
      E.length = L.length / 2 ∧
      (∀ {K : Type} [CommSemiring K] (u : X ⊕ A → K), u (Sum.inl z) = 0 → (∀ q ∈ Q, Ok u q) →
        u d + 2 * ls u E = ls (u ∘ Sum.inl) L) ∧
      ∀ β : X → ℕ, β z = 0 → (∀ x, β x ≤ 1) →
        ∃ α : A → ℕ, (∀ a, α a ≤ 1) ∧ ∀ q ∈ Q, Ok (Sum.elim β α) q := by
  intro n
  induction n with
  | zero =>
    intro L hL
    have : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨Empty, inferInstance, inferInstance, [], Sum.inl z, [], by simp, by simp, by simp,
      fun u hz _ => by simp [hz], fun β _ _ => ⟨Empty.elim, fun a => a.elim, by simp⟩⟩
  | succ n ih =>
    intro L hL
    match L, hL with
    | [], _ =>
      exact ⟨Empty, inferInstance, inferInstance, [], Sum.inl z, [], by simp, by simp, by simp,
        fun u hz _ => by simp [hz], fun β _ _ => ⟨Empty.elim, fun a => a.elim, by simp⟩⟩
    | [x], _ =>
      exact ⟨Empty, inferInstance, inferInstance, [], Sum.inl x, [], by simp, by simp, by simp,
        fun u hz _ => by simp, fun β _ _ => ⟨Empty.elim, fun a => a.elim, by simp⟩⟩
    | x :: y :: L, hL =>
      obtain ⟨A, i1, i2, Q, d', E, hA, hQ, hE, hs, hc⟩ := ih L (by simp at hL; omega)
      let f : X ⊕ A → X ⊕ (A ⊕ Fin 2) := Sum.map id Sum.inl
      let d : X ⊕ (A ⊕ Fin 2) := Sum.inr (Sum.inr 0)
      let e : X ⊕ (A ⊕ Fin 2) := Sum.inr (Sum.inr 1)
      refine ⟨A ⊕ Fin 2, inferInstance, inferInstance,
        adder (Sum.inl z) (Sum.inl x) (Sum.inl y) (f d') d e :: Q.map (ren f), d, e :: E.map f,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Fintype.card_sum, Fintype.card_fin, hA, List.length_cons]; omega
      · simp only [List.length_cons, List.length_map, hQ]; omega
      · simp only [List.length_cons, List.length_map, hE]; omega
      · intro K _ u hz hq
        have h1 := (ok_adder hz).1 (hq _ (List.mem_cons_self ..))
        have h2 := hs (u ∘ f) hz (fun q hqQ => (ok_ren f u q).1
          (hq _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hqQ))))
        have h3 : (u ∘ f) ∘ Sum.inl = u ∘ Sum.inl := rfl
        rw [h3] at h2
        simp only [ls_cons, ls_map, Function.comp_apply] at h2 ⊢
        rw [← h2]
        calc u d + 2 * (u e + ls (u ∘ f) E) = (u d + u e + u e) + 2 * ls (u ∘ f) E := by ring
          _ = _ := by rw [← h1]; ring
      · intro β hz hβ
        obtain ⟨α, hα, hok⟩ := hc β hz hβ
        set v := β x + β y + Sum.elim β α d' with hv
        have hd' : Sum.elim β α d' ≤ 1 := by rcases d' with a | a; exacts [hβ a, hα a]
        have hx := hβ x
        have hy := hβ y
        let α' : A ⊕ Fin 2 → ℕ := Sum.elim α ![v % 2, v / 2]
        have hf : Sum.elim β α' ∘ f = Sum.elim β α := by
          funext w; rcases w with a | a <;> rfl
        refine ⟨α', ?_, fun q hq => ?_⟩
        · rintro (a | i)
          · exact hα a
          · fin_cases i
            · show v % 2 ≤ 1; omega
            · show v / 2 ≤ 1; omega
        · rcases List.mem_cons.1 hq with rfl | hq
          · rw [ok_adder (by exact hz)]
            have h1 : Sum.elim β α' (f d') = Sum.elim β α d' := congrFun hf d'
            rw [h1]
            show β x + β y + Sum.elim β α d' = v % 2 + v / 2 + v / 2
            omega
          · obtain ⟨q, hq2, rfl⟩ := List.mem_map.1 hq
            rw [ok_ren, hf]; exact hok q hq2

/-- **All positions.**  `E` is a list of carries entering the lowest one. -/
theorem network : ∀ (n : ℕ) {X : Type} (z : X) (cols : Fin n → List X) (E : List X),
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Q : List (Eq4 (X ⊕ A)))
      (Z : List (X ⊕ A)) (out : Fin n → X ⊕ A),
      Fintype.card A ≤ 2 * (E.length + ∑ j, (cols j).length) ∧
      Q.length ≤ E.length + ∑ j, (cols j).length ∧
      (∀ {K : Type} [CommSemiring K] (u : X ⊕ A → K), u (Sum.inl z) = 0 → (∀ x ∈ Z, u x = 0) →
        (∀ q ∈ Q, Ok u q) → ∑ j, 2 ^ j.val * u (out j) =
          ls (u ∘ Sum.inl) E + ∑ j, 2 ^ j.val * ls (u ∘ Sum.inl) (cols j)) ∧
      ∀ β : X → ℕ, β z = 0 → (∀ x, β x ≤ 1) →
        ls β E + ∑ j, 2 ^ j.val * ls β (cols j) < 2 ^ n →
        ∃ α : A → ℕ, (∀ a, α a ≤ 1) ∧ (∀ x ∈ Z, Sum.elim β α x = 0) ∧
          ∀ q ∈ Q, Ok (Sum.elim β α) q := by
  intro n
  induction n with
  | zero =>
    intro X z cols E
    refine ⟨Empty, inferInstance, inferInstance, [], E.map Sum.inl, Fin.elim0, by simp, by simp,
      fun u _ hZ _ => ?_, fun β _ _ hlt => ⟨Empty.elim, fun a => a.elim, ?_, by simp⟩⟩
    · have : ls (u ∘ Sum.inl) E = 0 := by
        unfold ls
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        exact hZ _ (List.mem_map_of_mem he)
      simp [this]
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have h0 : ls β E = 0 := by simpa using hlt
      have := List.single_le_sum (l := E.map β) (fun _ _ => Nat.zero_le _) (β e)
        (List.mem_map_of_mem he)
      unfold ls at h0
      show β e = 0
      omega
  | succ n ih =>
    intro X z cols E
    obtain ⟨A₁, i1, i2, Q₁, d, E₁, hA₁, hQ₁, hE₁, hs₁, hc₁⟩ := column z _ (E ++ cols 0) le_rfl
    obtain ⟨A₂, j1, j2, Q₂, Z₂, out, hA₂, hQ₂, hs₂, hc₂⟩ :=
      ih (Sum.inl z : X ⊕ A₁) (fun j => (cols j.succ).map Sum.inl) E₁
    let f : X ⊕ A₁ → X ⊕ (A₁ ⊕ A₂) := Sum.map id Sum.inl
    let g : (X ⊕ A₁) ⊕ A₂ → X ⊕ (A₁ ⊕ A₂) := Sum.elim f (Sum.inr ∘ Sum.inr)
    have hgf : g ∘ Sum.inl = f := rfl
    have hfi : f ∘ Sum.inl = Sum.inl := rfl
    simp only [List.length_append] at hA₁ hQ₁ hE₁
    simp only [List.length_map, hE₁] at hA₂ hQ₂
    refine ⟨A₁ ⊕ A₂, inferInstance, inferInstance, Q₁.map (ren f) ++ Q₂.map (ren g), Z₂.map g,
      Fin.cons (f d) (g ∘ out), ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, Fin.sum_univ_succ]; omega
    · rw [List.length_append, List.length_map, List.length_map, Fin.sum_univ_succ]; omega
    · intro K _ u hz hZ hq
      have h1 := hs₁ (u ∘ f) hz fun q hqQ => (ok_ren f u q).1
        (hq _ (List.mem_append_left _ (List.mem_map_of_mem hqQ)))
      have h2 := hs₂ (u ∘ g) hz (fun x hx => hZ _ (List.mem_map_of_mem hx)) fun q hqQ =>
        (ok_ren g u q).1 (hq _ (List.mem_append_right _ (List.mem_map_of_mem hqQ)))
      have e1 : (u ∘ f) ∘ Sum.inl = u ∘ Sum.inl := rfl
      have e2 : (u ∘ g) ∘ Sum.inl = u ∘ f := rfl
      simp only [e1, e2, ls_map, ls_append] at h1 h2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
        pow_succ', mul_assoc, ← Finset.mul_sum]
      have h2' : ∑ j : Fin n, 2 ^ j.val * u ((g ∘ out) j) =
        ls (u ∘ f) E₁ + ∑ j : Fin n, 2 ^ j.val * ls (u ∘ Sum.inl) (cols j.succ) := h2
      rw [h2', mul_add, ← add_assoc, ← add_assoc, ← h1]; rfl
    · intro β hz hβ hlt
      obtain ⟨α₁, hα₁, hok₁⟩ := hc₁ β hz hβ
      have h1 := hs₁ (Sum.elim β α₁) hz hok₁
      have hel : Sum.elim β α₁ ∘ Sum.inl = β := rfl
      rw [hel, ls_append] at h1
      rw [Fin.sum_univ_succ] at hlt
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
        ← Finset.mul_sum] at hlt
      obtain ⟨α₂, hα₂, hZ₂, hok₂⟩ := hc₂ (Sum.elim β α₁) hz
        (by rintro (a | a); exacts [hβ a, hα₁ a]) (by
          simp only [ls_map, hel]; omega)
      have hg : Sum.elim β (Sum.elim α₁ α₂) ∘ g = Sum.elim (Sum.elim β α₁) α₂ := by
        funext w; rcases w with (a | a) | a <;> rfl
      have hf : Sum.elim β (Sum.elim α₁ α₂) ∘ f = Sum.elim β α₁ := by
        funext w; rcases w with a | a <;> rfl
      refine ⟨Sum.elim α₁ α₂, by rintro (a | a); exacts [hα₁ a, hα₂ a], fun x hx => ?_,
        fun q hq => ?_⟩
      · obtain ⟨x, hx2, rfl⟩ := List.mem_map.1 hx
        exact (congrFun hg x).trans (hZ₂ x hx2)
      · rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨q, hq2, rfl⟩ := List.mem_map.1 hq
          rw [ok_ren, hf]; exact hok₁ q hq2
        · obtain ⟨q, hq2, rfl⟩ := List.mem_map.1 hq
          rw [ok_ren, hg]; exact hok₂ q hq2

open _root_.FracDenom.Count in
/-- Bits are the binary digits of their weighted sum. -/
lemma dig_sum_bits : ∀ {n : ℕ} (b : Fin n → ℕ), (∀ j, b j ≤ 1) → ∀ i : Fin n,
    dig (∑ j, 2 ^ j.val * b j) i = b i := by
  intro n
  induction n with
  | zero => intro b _ i; exact i.elim0
  | succ n ih =>
    intro b hb i
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum]
    have h0 := hb 0
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [dig, Fin.val_zero, pow_zero, Nat.div_one]; omega
    · rw [← ih (fun j => b j.succ) (fun j => hb _) i]
      simp only [dig, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2; omega

open _root_.FracDenom.Count in
/-- The digits up to the length add up to the number of ones in the binary expansion. -/
lemma sum_dig_eq : ∀ {n a : ℕ}, a < 2 ^ n → ∑ j : Fin n, dig a j = (Nat.digits 2 a).sum := by
  intro n
  induction n with
  | zero => intro a h; have : a = 0 := by simpa using h
            subst this; simp
  | succ n ih =>
    intro a h
    rw [Fin.sum_univ_succ]
    have e : ∀ j : Fin n, dig a j.succ = dig (a / 2) j := fun j => by
      simp only [dig, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [Finset.sum_congr rfl fun j _ => e j, ih (by rw [pow_succ] at h; omega)]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [dig]
    · rw [Nat.digits_def' (by norm_num) ha]; simp [dig]

end FracDenom.CarrySave
