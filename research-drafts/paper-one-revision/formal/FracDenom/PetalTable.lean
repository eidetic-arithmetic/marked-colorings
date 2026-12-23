/-
At equality the membership counts in the common part and the
three private parts are z-m, m+x-z, m+z-x, 2m-z. The last
m symbols are unused by the prescribed first list.
-/
import FracDenom.PetalChoose

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m x y z : ℕ}
  {A D U V : State Ω k}

structure Table (m y z : ℕ) (A D U V : State Ω k) : Prop where
  au : meet A U = y
  av : meet A V = m
  uv : meet U V = m
  du : meet D U = m
  dv : meet D V = m
  shared : D.val ∩ (U.val ∪ V.val) = D.val ∩ V.val
  diff : (A.val ∩ (V.val \ D.val)).card = 2*m-z

theorem table (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hz : m ≤ z ∧ z ≤ 2*m) (hx : z ≤ x ∧ x ≤ z+m)
    (he : x+y = 2*z) (A D : State Ω k) (had : meet A D = x) :
    ∃ U V, Table m y z A D U V := by
  unfold meet at had
  have hD := D.property
  obtain ⟨T,ht,et,at'⟩ := take_in (a := z-m) (b := m) (A := A.val) (S := D.val)
    (by omega) (by omega) (by omega)
  have ha := remove A.val _ _ (subset_univ D.val)
  rw [inter_univ,A.property] at ha
  have h₁ := outside hn hk D
  obtain ⟨P,hp,ep,ap⟩ := take_in (a := m+z-x) (b := 2*m)
    (A := A.val) (S := univ \ D.val) (by omega) (by omega) (by omega)
  have hb := remove A.val _ _ hp
  have h₂ := card_sdiff_add_card_eq_card hp
  obtain ⟨Q,hq,eq,aq⟩ := take_in (a := 2*m-z) (b := 2*m)
    (A := A.val) (S := (univ \ D.val) \ P) (by omega) (by omega) (by omega)
  have pd := diff_left hp
  have qd := diff_left (hq.trans sdiff_subset)
  have pq := diff_left hq
  have tp := pd.mono_left ht
  have tq := qd.mono_left ht
  let U : State Ω k := ⟨T ∪ P,by rw [card_union_of_disjoint tp,et,ep]; omega⟩
  let V : State Ω k := ⟨T ∪ Q,by rw [card_union_of_disjoint tq,et,eq]; omega⟩
  have du : D.val ∩ U.val = T := by
    rw [show U.val = T ∪ P from rfl,inter_union_distrib_left,inter_eq_right.mpr ht,
      disjoint_iff_inter_eq_empty.mp pd,union_empty]
  have dv : D.val ∩ V.val = T := by
    rw [show V.val = T ∪ Q from rfl,inter_union_distrib_left,inter_eq_right.mpr ht,
      disjoint_iff_inter_eq_empty.mp qd,union_empty]
  refine ⟨U,V,?_,?_,?_,by rw [meet,du,et],by rw [meet,dv,et],?_,?_⟩
  · change (A.val ∩ (T ∪ P)).card = y
    rw [join_count _ tp,at',ap]; omega
  · change (A.val ∩ (T ∪ Q)).card = m
    rw [join_count _ tq,at',aq]; omega
  · change ((T ∪ P) ∩ (T ∪ Q)).card = _
    rw [← union_inter_distrib_left,disjoint_iff_inter_eq_empty.mp pq,union_empty,et]
  · rw [inter_union_distrib_left,du,dv,union_idempotent]
  rw [show V.val \ D.val = Q from ?_]
  · exact aq
  ext i
  have t := @ht i
  have q : i ∈ D.val → i ∉ Q := fun a b => disjoint_left.mp qd a b
  simp only [V,mem_sdiff,mem_union]
  tauto

end FracDenom.Petal
