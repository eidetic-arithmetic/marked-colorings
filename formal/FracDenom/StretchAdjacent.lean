/-
Symmetrize the two adjacent sizes without any real rounding.
-/
import FracDenom.StretchUniform

open SimpleGraph Finset
namespace FracDenom.Stretch.Clique

variable {V : Type} [Fintype V] [DecidableEq V] {n k d i : ℕ}

def layer (i b : ℕ) : Cuts V := fun S => if S.card = i then b else 0

theorem totals (V : Type) [Fintype V] [DecidableEq V] (i b : ℕ) :
    count (layer (V := V) i b) = (Fintype.card V).choose i * b ∧
      ∑ S : Finset V, S.card*layer i b S = i*((Fintype.card V).choose i*b) := by
  have h : univ.filter (fun S : Finset V => S.card = i) = powersetCard i univ := by
    ext; simp
  have hs : count (layer (V := V) i b) = (Fintype.card V).choose i*b := by
    unfold count layer
    rw [← sum_filter,h]
    simp
  refine ⟨hs,?_⟩
  rw [← hs,count,Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases he : S.card = i <;> simp [layer,he]

theorem mixture (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V)
    (hi : i+1 ≤ Fintype.card V) {a b : ℕ}
    (he : a+b = 2*k+d) (hf : i*a+(i+1)*b = Fintype.card V*k) :
    ∃ (m : ℕ) (w : Cuts V), 0 < m ∧ Symmetric w ∧ Layers w i ∧ Flat (m*k) (m*d) w := by
  let c := (Fintype.card V).choose i
  let e := (Fintype.card V).choose (i+1)
  let m := c*e
  let w : Cuts V := layer i (e*a)+layer (i+1) (c*b)
  have hs : Symmetric w := by intro A B h; simp [w,layer,h]
  have hc : 0 < c := Nat.choose_pos (by omega)
  have hu : 0 < e := Nat.choose_pos hi
  refine ⟨m,w,Nat.mul_pos hc hu,hs,?_,?_,?_⟩
  · intro S h
    by_contra! hn
    simp [w,layer,hn.1,hn.2] at h
  · have h : count w = c*(e*a)+e*(c*b) := by
      change count (layer (V := V) i (e*a)+layer (i+1) (c*b)) = _
      rw [show ∀ u v : Cuts V, count (u+v) = count u+count v from
        fun _ _ => by simp [count,sum_add_distrib],(totals ..).1,(totals ..).1]
    rw [h]; unfold m
    calc
      _ = c*e*(a+b) := by ring
      _ = _ := by rw [he];ring
  intro x
  have hx : Fintype.card V * load w x = Fintype.card V * (m*k) := by
    calc
      _ = ∑ y : V, load w y := by
        simp_rw [show ∀ y, load w y = load w x from fun _ => hs.row _ _]; simp
      _ = i*(c*(e*a))+(i+1)*(e*(c*b)) := by
        rw [first]
        simp only [w,Pi.add_apply,mul_add,sum_add_distrib]
        rw [(totals ..).2,(totals ..).2]
      _ = m * (i*a+(i+1)*b) := by unfold m; ring
      _ = _ := by rw [hf];ring
  exact Nat.eq_of_mul_eq_mul_left hn hx

theorem adjacent (V : Type) [Fintype V] [DecidableEq V] (hn : 0 < Fintype.card V)
    (k : ℕ) (hd : 0 < d) :
    ∃ (i m : ℕ) (w : Cuts V), i < Fintype.card V ∧
      0 < m ∧ Symmetric w ∧ Layers w i ∧ Flat (m*k) (m*d) w := by
  let T := 2*k+d
  let N := Fintype.card V*k
  let i := N/T
  let b := N%T
  have ht : 0 < T := by unfold T; omega
  have hb : b < T := Nat.mod_lt _ ht
  have hi : i < Fintype.card V := by
    rw [show i = N/T from rfl,Nat.div_lt_iff_lt_mul ht]
    exact Nat.mul_lt_mul_of_pos_left (by unfold T;omega) hn
  have h : i*(T-b)+(i+1)*b = N := by
    rw [Nat.succ_mul,← add_assoc,← mul_add,Nat.sub_add_cancel hb.le,
      mul_comm,add_comm]; exact Nat.mod_add_div ..
  obtain ⟨m,w,hm,hw⟩ := mixture V hn hi (Nat.sub_add_cancel hb.le : T-b+b = 2*k+d) h
  exact ⟨i,m,w,hi,hm,hw⟩

end FracDenom.Stretch.Clique
