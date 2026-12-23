/-
The anchor row records the number of spare symbols. No entry
of the matrix depends on the magnitude of a path length.
-/
import FracDenom.ExcessLine
import FracDenom.ExcessRay

open Finset SimpleGraph
namespace FracDenom.Excess.Core

variable {V Ω : Type} {G : SimpleGraph V} {P : Finset V} {r d k : ℕ}
    (C : Core G P r) [DecidableEq V]

abbrev Col := Finset C.sites ⊕ C.links
abbrev Row := C.sites ⊕ C.links

def test (i : C.links) (A : Finset C.sites) :=
  C.src i ∈ A ∧ (if C.len i % 2 = 0 then C.dst i ∉ A else C.dst i ∈ A)

instance (i : C.links) (A : Finset C.sites) : Decidable (C.test i A) := by
  unfold test; split <;> infer_instance

def table (o : C.sites) : C.Row → C.Col → ℤ
  | .inl v,.inl A =>
    if v = o then 1 - 2 * (if o ∈ A then 1 else 0)
    else (if v ∈ A then 1 else 0) - (if o ∈ A then 1 else 0)
  | .inl _,.inr _ => 0
  | .inr i,.inl A => if C.test i A then 1 else 0
  | .inr i,.inr j => if j = i then 1 else 0

def rhs (o : C.sites) : C.Row → ℤ
  | .inl v => if v = o then 1 else 0
  | .inr i => ↑(C.len i / 2)

theorem unit (o : C.sites) (i : C.Row) (j : C.Col) : C.table o i j ^ 2 ≤ 1 := by
  cases i <;> cases j <;> simp only [table] <;> (try split_ifs) <;> norm_num

def weights (z : C.Col → ℕ) (A : Finset C.sites) := z (.inl A)

def loadAt (z : C.Col → ℕ) (v : C.sites) :=
  ∑ A ∈ univ.filter (fun A : Finset C.sites => v ∈ A), C.weights z A

def used (z : C.Col → ℕ) (i : C.links) :=
  ∑ A ∈ univ.filter (C.test i), C.weights z A

structure Rules (o : C.sites) (d : ℕ) (z : C.Col → ℕ) : Prop where
  total : ∑ A, C.weights z A = 2 * C.loadAt z o + d
  flat : ∀ v, C.loadAt z v = C.loadAt z o
  slack : ∀ i, C.used z i + z (.inr i) = C.len i / 2 * d

variable (o : C.sites) (z : C.Col → ℕ)

theorem anchor : (∑ l, (C.table o (.inl o) l : ℝ) * (z l : ℝ)) =
    ((∑ A, C.weights z A : ℕ) : ℝ) - 2 * C.loadAt z o := by
  simp [Fintype.sum_sum_type,table,loadAt,weights,sub_mul,sum_sub_distrib,
    ite_mul,sum_filter,Finset.mul_sum]

theorem site {v : C.sites} (hv : v ≠ o) :
    (∑ l, (C.table o (.inl v) l : ℝ) * (z l : ℝ)) =
    (C.loadAt z v : ℝ) - C.loadAt z o := by
  simp [Fintype.sum_sum_type,table,loadAt,weights,hv,sub_mul,sum_sub_distrib,ite_mul,sum_filter]

theorem link (i : C.links) :
    (∑ l, (C.table o (.inr i) l : ℝ) * (z l : ℝ)) =
    (C.used z i : ℝ) + z (.inr i) := by
  simp [Fintype.sum_sum_type,table,used,weights,ite_mul,sum_filter]

theorem point_iff : Point (C.table o) (C.rhs o) d z ↔ C.Rules o d z := by
  constructor
  · intro h
    constructor
    · have := h (.inl o)
      rw [C.anchor,sub_eq_iff_eq_add] at this
      simp only [rhs,ite_true,Int.cast_one,mul_one,add_comm (d:ℝ)] at this
      exact_mod_cast this
    · intro v
      by_cases e : v = o
      · rw [e]
      have := h (.inl v)
      rw [C.site o z e] at this
      simpa [rhs,e,sub_eq_zero] using this
    intro i
    have := h (.inr i)
    rw [C.link,mul_comm] at this
    simp only [rhs] at this
    exact_mod_cast this
  · intro h
    rintro (v|i)
    · by_cases e : v = o
      · rw [e,C.anchor,h.total]
        simp [rhs]
      rw [C.site o z e,h.flat]
      simp [rhs,e]
    rw [C.link,mul_comm]
    simp only [rhs]
    exact_mod_cast h.slack i

theorem load_add (w : C.Col → ℕ) (v : C.sites) :
    C.loadAt (z+w) v = C.loadAt z v + C.loadAt w v := by
  simp [loadAt,weights,sum_add_distrib]

variable [Fintype Ω] [DecidableEq Ω]

theorem observed {F : Lists C.sites Ω k} {z : C.Col → ℕ} (hz : C.weights z = F.mult) (i) :
    C.used z i = charge (C.len i) (F.colors (C.src i)) (F.colors (C.dst i)) := by
  rw [used,hz,F.sum_mult (C.test i)]
  unfold charge
  split <;> rename_i h <;> congr 1 <;> ext <;> simp [test,h]

theorem loadAt_mult {F : Lists C.sites Ω k} {z : C.Col → ℕ} (hz : C.weights z = F.mult) (v) :
    C.loadAt z v = k := by
  rw [loadAt,hz,F.sum_mult (fun A => v ∈ A)]
  simp [F.size]

theorem encode (F : Lists C.sites Ω k) (hn : Fintype.card Ω = 2*k+d) (hf : C.Fits d F) :
    ∃ z, Point (C.table o) (C.rhs o) d z ∧ C.weights z = F.mult ∧ C.loadAt z o = k := by
  let z : C.Col → ℕ := Sum.elim F.mult (fun i => C.len i/2*d -
    charge (C.len i) (F.colors (C.src i)) (F.colors (C.dst i)))
  have he : C.weights z = F.mult := rfl
  have hl := C.loadAt_mult he
  refine ⟨z,(C.point_iff ..).mpr ⟨?_,fun v => (hl v).trans (hl o).symm,?_⟩,he,hl o⟩
  · rw [he,hl]
    simpa [hn] using F.sum_mult (fun _ => True)
  intro i
  rw [C.observed he]
  exact Nat.add_sub_of_le (hf i)

theorem decode (hz : Point (C.table o) (C.rhs o) d z) :
    ∃ (F : Lists C.sites (Fin (2 * C.loadAt z o + d)) (C.loadAt z o)),
      C.Fits d F ∧ C.weights z = F.mult := by
  obtain ⟨ht,hf,hl⟩ := (C.point_iff ..).mp hz
  obtain ⟨g,_,he⟩ := list_of_counts _ ht
  let c (v : C.sites) := univ.filter fun i => v ∈ g i
  have hs v : (c v).card = C.loadAt z o := (he _).trans (hf v)
  let F : Lists C.sites _ (C.loadAt z o) := ⟨c,hs,fun _ _ e => False.elim e⟩
  have hw : C.weights z = F.mult := by
    have h (i) : F.cls i = g i := by ext; simp [F,Fold.cls,c]
    funext A
    simp only [Fold.mult,h]
    rw [he (fun J => J = A)]
    simp [sum_filter]
  refine ⟨F,fun i => ?_,hw⟩
  rw [← C.observed hw]
  exact (Nat.le_add_right ..).trans_eq (hl i)

end FracDenom.Excess.Core
