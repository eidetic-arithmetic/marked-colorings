import Std

/- Arithmetic of simultaneous center deletion, for all ranks and residues.
   The input lists separate nonpositive and positive center surpluses. -/
namespace StahlBatch

def Fits : List Int → List Nat → Prop
  | [], [] => True
  | x :: xs, a :: as => (a : Int) ≤ -x ∧ Fits xs as
  | _, _ => False

private theorem nonposSum (xs : List Int) (h : ∀ x ∈ xs, x ≤ 0) : xs.sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.sum_cons]
    omega

private theorem trim (xs : List Int) (h : ∀ x ∈ xs, x ≤ 0)
    (w : Nat) (hw : (w : Int) ≤ -xs.sum) :
    ∃ marks : List Nat, Fits xs marks ∧ marks.sum = w ∧ marks.length = xs.length := by
  induction xs generalizing w with
  | nil =>
    simp only [List.sum_nil] at hw
    exact ⟨[], trivial, by simp; omega, rfl⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons] at hw
    let a := min w (-x).toNat
    have ha : (a : Int) ≤ -x := by unfold a; omega
    have hw' : ((w - a : Nat) : Int) ≤ -xs.sum := by
      have := nonposSum xs h.2
      unfold a
      omega
    obtain ⟨ms,hfit,hs,hl⟩ := ih h.2 (w-a) hw'
    exact ⟨a :: ms, ⟨ha,hfit⟩, by rw [List.sum_cons,hs]; unfold a; omega,
      by simp [hl]⟩

private theorem positiveSum (ys : List Int) (h : ∀ y ∈ ys, 0 < y) :
    (ys.length : Int) ≤ ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.sum_cons,List.length_cons]
    omega

theorem batch (r d j : Nat) (xs ys : List Int)
    (hn : 2*(r+d) ≤ (xs ++ ys).length)
    (hx : ∀ x ∈ xs, x ≤ 0) (hy : ∀ y ∈ ys, 0 < y)
    (total : (xs ++ ys).sum = ((xs ++ ys).length : Int) - 2*r - 1 - j)
    (pairBound : 2*(d : Int) - j ≤ ((xs ++ ys).take (2*(r+d))).sum) :
    ∃ (m : Nat) (marks : List Nat),
      2*(r+d) < m ∧ m ≤ xs.length ∧ Fits (xs.take m) marks ∧
      marks.length = m ∧ marks.sum + m = j + 2*r + 1 := by
  rw [List.length_append] at hn
  rw [List.sum_append,List.length_append] at total
  have hlen : 2*(r+d) < xs.length := by
    apply Nat.lt_of_not_ge
    intro h
    rw [List.take_append,List.take_of_length_le h,List.sum_append] at pairBound
    let a := 2*(r+d)-xs.length
    have hh := positiveSum (ys.drop a) fun y hmem => hy y (List.drop_subset a ys hmem)
    rw [List.length_drop] at hh
    have eq := congrArg List.sum (List.take_append_drop a ys)
    rw [List.sum_append] at eq
    unfold a at hh eq
    omega
  let m := min xs.length (j+2*r+1)
  have hm : m ≤ xs.length := Nat.min_le_left _ _
  have hs : ((j+2*r+1-m : Nat) : Int) ≤ -(xs.take m).sum := by
    by_cases hc : xs.length ≤ j+2*r+1
    · have he : m = xs.length := Nat.min_eq_left hc
      rw [he,List.take_of_length_le (Nat.le_refl _)]
      have := positiveSum ys hy
      omega
    · have he : m = j+2*r+1 := Nat.min_eq_right (by omega)
      rw [he,Nat.sub_self]
      have := nonposSum (xs.take (j+2*r+1)) fun z hz => hx z (List.take_subset _ _ hz)
      omega
  obtain ⟨ms,hfit,hws,hl⟩ := trim (xs.take m)
    (fun z hz => hx z (List.take_subset _ _ hz)) _ hs
  have hfirst : ((xs ++ ys).take (2*(r+d))).sum ≤ 0 := by
    rw [List.take_append_of_le_length (Nat.le_of_lt hlen)]
    exact nonposSum _ fun z hz => hx z (List.take_subset _ _ hz)
  rw [List.length_take] at hl
  exact ⟨m, ms, by unfold m; omega, hm, hfit, by omega, by unfold m at *; omega⟩

#print axioms batch
end StahlBatch
