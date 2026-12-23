/-
Integer extension at equality. Split each of the four regions of the
given pair into the four possible patterns of the two new lists.
-/
import FracDenom.BalanceBound

open Finset
namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k x y z g h : ℕ}

theorem cross {A D P Q R S T L M N : Finset Ω}
    (u : Parts A D P Q R S) (v : Parts A D T L M N) :
    (pack P Q R S ∩ pack T L M N ∩ A).card = (P ∩ T).card + (Q ∩ L).card ∧
    ((pack T L M N ∩ A) ∩ D).card = T.card := by
  have w : Parts A D (P ∩ T) (Q ∩ L) (R ∩ M) (S ∩ N) :=
    ⟨inter_subset_left.trans u.p,inter_subset_left.trans u.q,inter_subset_left.trans u.r,
     fun o ho => u.s o (mem_inter.mp ho).1⟩
  have e : pack (P ∩ T) (Q ∩ L) (R ∩ M) (S ∩ N) = pack P Q R S ∩ pack T L M N := by
    apply eq_of_subset_of_card_le
    · unfold pack
      apply subset_inter
      · exact union_subset_union (union_subset_union
          (union_subset_union inter_subset_left inter_subset_left) inter_subset_left)
          inter_subset_left
      · exact union_subset_union (union_subset_union
          (union_subset_union inter_subset_right inter_subset_right) inter_subset_right)
          inter_subset_right
    · exact le_of_eq ((u.common v).trans w.tally.1.symm)
  rw [← e,inter_assoc (pack T L M N)]
  exact ⟨w.tally.2.1,v.tally.2.2.2⟩

structure Table (m y z : ℕ) (A D U V : State Ω k) : Prop where
  au : meet A U = y
  du : meet D U = 80*m
  dv : meet D V = 64*m
  av : meet A V = 32*m
  uv : meet U V = 64*m
  uva : (U.val ∩ V.val ∩ A.val).card = 20*m
  dva : (D.val ∩ (A.val ∪ V.val)).card = 64*m + z

set_option maxHeartbeats 800000 in
theorem table [Fintype Ω] (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (hx : 28*m ≤ x ∧ x ≤ 36*m) (hy : 28*m ≤ y ∧ y ≤ 36*m)
    (he : x+y = 2*z+56*m) (A D : State Ω k) (had : meet A D = x) :
    ∃ U V, Table m y z A D U V := by
  let g := x-z-20*m
  let h := y-z-20*m
  have law : 4*m ≤ g ∧ g ≤ 12*m ∧ 4*m ≤ h ∧ h ≤ 12*m ∧
      g+h = 16*m ∧ x = g+z+20*m ∧ y = h+z+20*m := by unfold g h; omega
  have ha := A.property
  have hd := D.property
  unfold meet at had
  have h₁ := card_sdiff_add_card_inter A.val D.val
  have h₂ := card_sdiff_add_card_inter D.val A.val
  rw [inter_comm] at h₂
  have h₃ := card_union_add_card_inter A.val D.val
  have h₄ := card_sdiff_add_card_eq_card (subset_univ (A.val ∪ D.val))
  rw [card_univ] at h₄
  obtain ⟨P,hP,T,hT,hp,ht,hpt⟩ := portion (A.val ∩ D.val)
    (show Allowed _ (z+20*m) (g+20*m) (20*m) by clear * - law had; unfold Allowed; omega)
  obtain ⟨Q,hQ,L,hL,hq,hl,hql⟩ := portion (A.val \ D.val)
    (show Allowed _ h (12*m-g) 0 by clear * - law had h₁ ha hk hx; unfold Allowed; omega)
  obtain ⟨R,hR,M,hM,hr,hm,hrm⟩ := portion (D.val \ A.val)
    (show Allowed _ (96*m-y-g) (44*m-g) (44*m-g) by clear * - law had h₂ hd hk hx hy; unfold Allowed; omega)
  obtain ⟨S,hS,N,hN,hs,hv,hsn⟩ := portion (univ \ (A.val ∪ D.val))
    (show Allowed _ g (20*m+g) g by clear * - law h₃ h₄ ha hd hn hk had; unfold Allowed; omega)
  have hu : Parts A.val D.val P Q R S :=
    ⟨hP,hQ,hR,fun _ t => (mem_sdiff.mp (hS t)).2⟩
  have hw : Parts A.val D.val T L M N :=
    ⟨hT,hL,hM,fun _ t => (mem_sdiff.mp (hN t)).2⟩
  obtain ⟨u₁,u₂,u₃,_⟩ := hu.tally
  obtain ⟨v₁,v₂,v₃,_⟩ := hw.tally
  obtain ⟨e₁,e₂⟩ := cross hu hw
  have hU : (pack P Q R S).card = k := by clear * - law u₁ hp hq hr hs hk hy; omega
  have hV : (pack T L M N).card = k := by clear * - law v₁ ht hl hm hv hk; omega
  refine ⟨⟨_,hU⟩,⟨_,hV⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [meet_comm]; exact u₂.trans (by clear * - law hp hq; omega)
  · rw [meet_comm]; exact u₃.trans (by clear * - law hp hr hy; omega)
  · rw [meet_comm]; exact v₃.trans (by clear * - law ht hm; omega)
  · rw [meet_comm]; exact v₂.trans (by clear * - law ht hl; omega)
  · exact (hu.common hw).trans (by clear * - law hpt hql hrm hsn; omega)
  · exact e₁.trans (by clear * - law hpt hql; omega)
  change (D.val ∩ (A.val ∪ pack T L M N)).card = _
  have e := union_count D.val A.val (pack T L M N)
  rw [inter_comm D.val A.val,inter_comm D.val (pack T L M N),
    show D.val ∩ (A.val ∩ pack T L M N) = pack T L M N ∩ A.val ∩ D.val by
      ext; simp; tauto] at e
  clear * - e e₂ ht law had v₃ hm
  omega

end FracDenom.Balance
