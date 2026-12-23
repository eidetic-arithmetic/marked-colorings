/-
Complete the table on the original symbols. E and F are forced
complements. W takes z symbols from A inside D and the prescribed
remainder from the private part of V.
-/
import FracDenom.PetalTable

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m x y z : ℕ}
  {A D U V : State Ω k}

theorem Table.fillF (t : Table m y z A D U V)
    (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) :
    ∃ F, apart F U ∧ apart F V ∧ meet F D = 2*m := by
  obtain ⟨F,fu,fv,ef⟩ := opposite hn hk U V t.uv
  refine ⟨F,fu,fv,?_⟩
  have h := remove D.val _ _ (subset_univ (U.val ∪ V.val))
  rw [inter_univ,D.property,t.shared,← meet,t.dv] at h
  rw [meet_comm,meet,ef]; omega

omit [Fintype Ω] in
theorem Table.fillW (t : Table m y z A D U V) (hk : k = 3*m)
    (hz : m ≤ z ∧ z ≤ 2*m) (hx : z ≤ meet A D) :
    ∃ W, W.val ⊆ D.val ∪ V.val ∧ meet A W = 2*m ∧ meet D W = z := by
  have h₁ := card_sdiff_add_card_inter V.val D.val
  rw [V.property,inter_comm,← meet,t.dv] at h₁
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq (show z ≤ (A.val ∩ D.val).card from hx)
  obtain ⟨Q,hq,eq,aq⟩ := take_in (a := 2*m-z) (b := k-z)
    (A := A.val) (S := V.val \ D.val) (by omega) t.diff.ge (by rw [t.diff]; omega)
  have pd := hp.trans inter_subset_right
  have qd := diff_left hq
  have pq := qd.mono_left pd
  refine ⟨⟨P ∪ Q,by rw [card_union_of_disjoint pq,ep,eq]; omega⟩,
    union_subset_union pd (hq.trans sdiff_subset),?_,?_⟩
  · change (A.val ∩ (P ∪ Q)).card = _
    rw [join_count _ pq,inter_eq_right.mpr (hp.trans inter_subset_left),ep,aq]; omega
  change (D.val ∩ (P ∪ Q)).card = _
  rw [inter_union_distrib_left,inter_eq_right.mpr pd,disjoint_iff_inter_eq_empty.mp qd,
    union_empty,ep]

theorem add_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (hz : m ≤ z ∧ z ≤ 2*m) (hx : z ≤ x ∧ x ≤ z+m)
    (he : x+y = 2*z) (A D : State Ω k) (had : meet A D = x) :
    ∃ U V W E F, Sum m A D U V W E F ∧ meet A U = y ∧ meet D W = z ∧
      meet D U = m ∧ meet U V = m ∧ meet A V = m ∧ meet A W = 2*m ∧ meet F D = 2*m := by
  obtain ⟨U,V,t⟩ := table hn hk hz hx he A D had
  obtain ⟨F,fu,fv,fd⟩ := t.fillF hn hk
  obtain ⟨W,hW,aw,dw⟩ := t.fillW hk hz (by rw [had]; exact hx.1)
  obtain ⟨E,ed,ev,_⟩ := opposite hn hk D V t.dv
  have ew : apart E W := (disjoint_union_right.mpr ⟨ed,ev⟩).mono_right hW
  exact ⟨U,V,W,E,F,⟨t.du.ge,t.uv.le,t.av.le,aw.ge,fd.ge,fu,fv,ed,ev,ew⟩,
    t.au,dw,t.du,t.uv,t.av,aw,fd⟩

end FracDenom.Petal
