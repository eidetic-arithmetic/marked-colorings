/-
Schedules read a single independent set of the sparse graph.
Every partially occupied fiber can be enlarged in the averages,
simultaneously. Small vertices use the initial slots, in separate
residue classes according to a fixed proper coloring.
-/
import FracDenom.GirthSparse

open Finset SimpleGraph
namespace FracDenom.Girth

variable {P : Type} [DecidableEq P] {p n : ℕ}
    {R : SimpleGraph P} {G : SimpleGraph (Point P n)}
    {I : Finset (Point P n)}

def slice (I : Finset (Point P n)) (v : P) := univ.filter fun i => (v,i) ∈ I
def count (I : Finset (Point P n)) (v : P) := (slice I v).card

@[simp] theorem mem_slice {v : P} {i : Fin n} : i ∈ slice I v ↔ (v,i) ∈ I := by simp [slice]

theorem count_le (I : Finset (Point P n)) (v : P) : count I v ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

def boost (p n a : ℕ) := if 2*p*a < n then 2*a else min n (a+1)

theorem bound_boost (hp : 0 < p) (n a : ℕ) : boost p n a ≤ n := by
  unfold boost
  split
  · rename_i h
    have he : 2*a ≤ 2*p*a := by gcongr; exact Nat.le_mul_of_pos_right _ hp
    omega
  · exact min_le_left ..

theorem to_boost {a : ℕ} (h : a ≤ n) (p : ℕ) : a ≤ boost p n a := by
  unfold boost; split <;> omega

theorem partial_boost {a : ℕ} (h : 0 < a) (h' : a < n) (p : ℕ) : a < boost p n a := by
  unfold boost; split <;> omega

theorem Links.holes (h : Links R p G) (hi : G.IsIndepSet (I : Set (Point P n)))
    {v w : P} (he : R.Adj v w) (hv : 0 < count I v) (hw : n ≤ 2*p*count I w) :
    2*p*count I v < n-count I w := by
  by_contra! ha
  obtain ⟨a,ha,b,hb,hab⟩ := h.hit he (slice I v) (slice I w) hv hw ha
  exact hi (mem_slice.mp ha) (mem_slice.mp hb) hab.ne hab

theorem Links.small (h : Links R p G) (hi : G.IsIndepSet (I : Set (Point P n))) (hn : 0 < n)
    {v w : P} (he : R.Adj v w) (hw : n ≤ 2*p*count I w) :
    2*p*count I v < n := by
  by_cases hv : 0 < count I v
  · exact (h.holes hi he hv hw).trans_le (Nat.sub_le ..)
  · rw [Nat.eq_zero_of_not_pos hv,mul_zero]
    exact hn

structure Schedule (R : SimpleGraph P) (n : ℕ) (a : P → ℕ) where
  colors : P → Finset (Fin n)
  size : ∀ v, (colors v).card = a v
  separate : ∀ ⦃v w⦄, R.Adj v w → Disjoint (colors v) (colors w)

omit [DecidableEq P] in
theorem Schedule.trim {a b : P → ℕ} (s : Schedule R n b) (h : ∀ i, a i ≤ b i) :
    Nonempty (Schedule R n a) := by
  choose f hf hc using fun v => exists_subset_card_eq ((h v).trans_eq (s.size v).symm)
  exact ⟨⟨f,hc,fun v w e => (s.separate e).mono (hf v) (hf w)⟩⟩

def slots (p n a : ℕ) (i : Fin p) : Finset ℕ :=
  if 2*p*a < n then (range (2*a)).image (fun j => p*j+i.val) else Ico (n-boost p n a) n

omit [DecidableEq P] in
theorem early {i : Fin p} {a j : ℕ} (ha : 2*p*a < n) (hs : j ∈ slots p n a i) :
    j < 2*p*a ∧ j % p = i.val := by
  rw [slots,ite_eq_left ha] at hs
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
  have h := Nat.mul_le_mul_left p (show k+1 ≤ 2*a from mem_range.mp hk)
  rw [Nat.mul_succ,show p*(2*a) = 2*p*a by ring] at h
  exact ⟨by omega,by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt i.isLt]⟩

omit [DecidableEq P] in
theorem late {i : Fin p} {a j : ℕ} (ha : n ≤ 2*p*a) (hs : j ∈ slots p n a i) :
    n-boost p n a ≤ j ∧ j < n := by
  rw [slots,ite_eq_right ha.not_gt] at hs
  exact mem_Ico.mp hs

omit [DecidableEq P] in
theorem slots_lt {i : Fin p} {a : ℕ} : ∀ j ∈ slots p n a i, j < n := by
  intro j hs
  rcases lt_or_ge (2*p*a) n with h | h
  · exact (early h hs).1.trans h
  · exact (late h hs).2

omit [DecidableEq P] in
theorem slots_size (hp : 0 < p) (n a : ℕ) (i : Fin p) :
    (slots p n a i).card = boost p n a := by
  unfold slots
  split
  · rename_i h
    have f : Function.Injective (fun j : ℕ => p*j+i.val) := by
      intro u v he
      exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)
    rw [card_image_of_injective _ f,card_range,boost,ite_eq_left h]
  · rw [Nat.card_Ico,Nat.sub_sub_self (bound_boost hp n a)]

theorem Links.scheduled (h : Links R p G) (hp : 0 < p) (hn : 0 < n)
    (C : R.Coloring (Fin p)) (hi : G.IsIndepSet (I : Set (Point P n))) :
    Nonempty (Schedule R n (fun v => boost p n (count I v))) := by
  let S (v : P) := (slots p n (count I v) (C v)).attachFin (n := n) slots_lt
  have aux (v w : P) (he : R.Adj v w) (hw : n ≤ 2*p*count I w) (j : ℕ)
      (hv : j ∈ slots p n (count I v) (C v)) (hw' : j ∈ slots p n (count I w) (C w)) :
      False := by
    have ha := (early (h.small hi hn he hw) hv).1
    have hb := (late hw hw').1
    have hc := h.holes hi he (by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at ha) hw
    rw [boost,ite_eq_right hw.not_gt] at hb
    omega
  refine ⟨⟨S,fun v => (card_attachFin ..).trans (slots_size hp ..),?_⟩⟩
  intro v w he
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  simp only [S,mem_attachFin] at hj hj'
  rcases lt_or_ge (2*p*count I v) n with hv | hv
  · rcases lt_or_ge (2*p*count I w) n with hw | hw
    · exact C.valid he (Fin.ext ((early hv hj).2.symm.trans (early hw hj').2))
    · exact aux _ _ he hw _ hj hj'
  · exact aux _ _ he.symm hv _ hj' hj

theorem Links.exact (h : Links R p G) (hp : 0 < p) (hn : 0 < n)
    (C : R.Coloring (Fin p)) (hi : G.IsIndepSet (I : Set (Point P n))) :
    Nonempty (Schedule R n (count I)) :=
  (h.scheduled hp hn C hi).some.trim fun v => to_boost (count_le I v) p

end FracDenom.Girth
