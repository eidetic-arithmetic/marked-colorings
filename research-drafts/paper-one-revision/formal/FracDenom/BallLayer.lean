/-
A thin intermediate layer. The two vertex bills overlap on
exactly that layer and omit every center.
-/
import FracDenom.BallForest

open SimpleGraph Finset
namespace FracDenom.Balls

variable {V I : Type} [Fintype V] {G : SimpleGraph V} {a : I → V} {d : V → ℕ}
    {L R t : ℕ}

theorem thin (d : V → ℕ) (h : L < R) :
    ∃ t, L < t ∧ t ≤ R ∧ {v | d v = t}.ncard ≤ Fintype.card V/(R-L) := by
  classical
  let f (i : ℕ) := (univ.filter (fun v => d v = i)).card
  obtain ⟨t,ht,hm⟩ := (Ioc L R).exists_min_image f ⟨R,mem_Ioc.mpr ⟨h,le_rfl⟩⟩
  have hf := sum_le_sum (s := Ioc L R) fun i hi => hm i hi
  unfold f at hf
  rw [sum_const,smul_eq_mul,Nat.card_Ioc,sum_card_fiberwise_eq_card_filter] at hf
  refine ⟨t,(mem_Ioc.mp ht).1,(mem_Ioc.mp ht).2,?_⟩
  have he : {v | d v = t} = ↑(univ.filter (fun v => d v = t)) := by ext; simp
  rw [he,Set.ncard_coe_finset,Nat.le_div_iff_mul_le (by omega),mul_comm]
  exact hf.trans (card_filter_le .. |>.trans_eq card_univ)

theorem total [Nonempty I] (h : Levels G a d) (ht : 0 < t) :
    (interior d t).ncard+(exterior d t).ncard+1 ≤
      Fintype.card V + {v | d v = t}.ncard := by
  have he : interior d t ∩ exterior d t = {v | d v = t} := by
    ext v; simp [interior,exterior];omega
  let i := Classical.arbitrary I
  have ha : a i ∉ interior d t ∪ exterior d t := by simp [interior,exterior,h.zero i,ht.ne']
  have hl := (insert (a i) (interior d t ∪ exterior d t)).ncard_le_card
  rw [Set.ncard_insert_of_notMem ha,Nat.card_eq_fintype_card] at hl
  have hu := Set.ncard_union_add_ncard_inter (interior d t) (exterior d t)
  rw [he] at hu
  omega

end FracDenom.Balls
