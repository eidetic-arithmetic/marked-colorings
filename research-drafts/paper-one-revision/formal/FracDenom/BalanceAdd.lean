/-
The two remaining lists certify a common part of size 64m and
pass the output count to the other anchor.
-/
import FracDenom.BalanceTable

open Finset
namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k x y z : ℕ} {A D U V : State Ω k}

theorem Table.fillF (t : Table m y z A D U V) (hk : k = 96*m) (hy : y ≤ 36*m) :
    ∃ F : State Ω k, meet F U = 76*m ∧ meet F V = 84*m ∧ meet F A = 20*m := by
  let C := V.val \ (A.val \ U.val)
  have h₁ := card_sdiff_add_card_inter V.val (A.val \ U.val)
  have h₂ := card_sdiff_add_card_inter (V.val ∩ A.val) U.val
  rw [show V.val ∩ (A.val \ U.val) = (V.val ∩ A.val) \ U.val by ext; simp; tauto] at h₁
  rw [show V.val ∩ A.val ∩ U.val = U.val ∩ V.val ∩ A.val by ext; simp; tauto,
    t.uva,inter_comm V.val A.val] at h₂
  have hV := t.av
  have hC : C.card = 84*m := by
    unfold C
    rw [V.property,inter_comm V.val A.val] at h₁
    unfold meet at hV
    omega
  have h₃ := union_count U.val V.val A.val
  rw [← inter_assoc,t.uva,inter_comm U.val A.val] at h₃
  have h₄ := card_sdiff_add_card_inter U.val (V.val ∪ A.val)
  rw [U.property] at h₄
  have hu := t.au
  have hv := t.uv
  unfold meet at hu hv
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq
    (show 12*m ≤ (U.val \ (V.val ∪ A.val)).card by omega)
  obtain ⟨hz,hw⟩ := disjoint_union_right.mp (show Disjoint P (V.val ∪ A.val)
    from disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hP h)).2 g)
  have hpc := hz.mono_right (show C ⊆ V.val from sdiff_subset)
  have hcu : C ∩ U.val = U.val ∩ V.val := by ext; simp [C]; tauto
  have hca : C ∩ A.val = U.val ∩ V.val ∩ A.val := by ext; simp [C]; tauto
  refine ⟨⟨P ∪ C,by rw [card_union_of_disjoint hpc,hp,hC]; omega⟩,?_,?_,?_⟩
  · change ((P ∪ C) ∩ U.val).card = _
    rw [union_inter_distrib_right,inter_eq_left.mpr (hP.trans sdiff_subset),
      card_union_of_disjoint (hpc.mono_right inter_subset_left),hcu,hp,hv]
    omega
  · change ((P ∪ C) ∩ V.val).card = _
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hz,empty_union,
      inter_eq_left.mpr (show C ⊆ V.val from sdiff_subset),hC]
  change ((P ∪ C) ∩ A.val).card = _
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hw,empty_union,hca,t.uva]

variable [Fintype Ω]

theorem neighbor (hn : Fintype.card Ω = 256*m) (hk : k = 96*m) (A U : State Ω k)
    {v : ℕ} (hl : 32*m ≤ meet A U + v) (hh : meet A U + v ≤ 96*m) :
    ∃ V : State Ω k, apart U V ∧ meet A V = v := by
  have h₁ := card_sdiff_add_card_inter A.val U.val
  have h₂ := card_union_add_card_inter A.val U.val
  have h₃ := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ U.val))
  rw [card_univ] at h₃
  rw [A.property] at h₁
  rw [A.property,U.property] at h₂
  unfold meet at hl hh
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show v ≤ (A.val \ U.val).card by omega)
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq
    (show k-v ≤ (univ \ (A.val ∪ U.val)).card by omega)
  have hpa := hP.trans sdiff_subset
  have hpu : Disjoint U.val P := disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hP g)).2 h
  obtain ⟨ha,hu⟩ := disjoint_union_left.mp (show Disjoint (A.val ∪ U.val) Q
    from disjoint_left.mpr fun _ h g => (mem_sdiff.mp (hQ g)).2 h)
  refine ⟨⟨P ∪ Q,by rw [card_union_of_disjoint (ha.mono_left hpa),hp,hq]; omega⟩,
    disjoint_union_right.mpr ⟨hpu,hu⟩,?_⟩
  change (A.val ∩ (P ∪ Q)).card = _
  rw [inter_union_distrib_left,inter_eq_right.mpr hpa,disjoint_iff_inter_eq_empty.mp ha,
    union_empty,hp]

theorem Table.fillE (t : Table m y z A D U V) (hn : Fintype.card Ω = 256*m) (hk : k = 96*m) :
    ∃ E W : State Ω k, apart A E ∧ apart V E ∧ apart W E ∧ meet D W = z := by
  let C := univ \ (A.val ∪ V.val)
  have e : C.card = k := by
    have h := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ V.val))
    have hu := card_union_add_card_inter A.val V.val
    have ha := t.av
    unfold meet at ha
    rw [card_univ] at h
    rw [A.property,V.property] at hu
    unfold C
    omega
  let E : State Ω k := ⟨C,e⟩
  have he : meet D E + z = 32*m := by
    have h := card_sdiff_add_card_inter D.val (A.val ∪ V.val)
    rw [t.dva,D.property] at h
    change (D.val ∩ C).card + z = _
    rw [show D.val ∩ C = D.val \ (A.val ∪ V.val) by ext; simp [C]]
    omega
  obtain ⟨W,hw,hz⟩ := neighbor hn hk D E (v := z) he.ge (by omega)
  have hd : Disjoint (A.val ∪ V.val) E.val :=
    disjoint_left.mpr fun _ h g => (mem_sdiff.mp g).2 h
  exact ⟨E,W,(disjoint_union_left.mp hd).1,(disjoint_union_left.mp hd).2,sym _ _ hw,hz⟩

theorem add_fill (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (hx : 28*m ≤ x ∧ x ≤ 36*m) (hy : 28*m ≤ y ∧ y ≤ 36*m)
    (he : x+y = 2*z+56*m) (A D : State Ω k) (had : meet A D = x) :
    ∃ U V W E F : State Ω k, Add m A D U V W E F ∧ meet A U = y ∧ meet D W = z ∧
      meet D U = 80*m ∧ meet D V = 64*m ∧ meet U V = 64*m ∧
      meet F U = 76*m ∧ meet F V = 84*m ∧ meet F A = 20*m := by
  obtain ⟨U,V,t⟩ := table hn hk hx hy he A D had
  obtain ⟨F,fu,fv,fa⟩ := t.fillF hk hy.2
  obtain ⟨E,W,ae,ve,we,dw⟩ := t.fillE hn hk
  exact ⟨U,V,W,E,F,⟨t.du.ge,t.dv.ge,t.uv.le,fu.ge,fv.ge,fa.le,ae,ve,we⟩,
    t.au,dw,t.du,t.dv,t.uv,fu,fv,fa⟩

end FracDenom.Balance
