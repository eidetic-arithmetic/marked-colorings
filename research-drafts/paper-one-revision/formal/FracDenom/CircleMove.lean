/-
The two left readings agree at equality for unit input mass. At the
next price they permit any number of exchanges up to the input fold.
-/
import FracDenom.Slider
import FracDenom.CircleMonoid
import FracDenom.VetoRange

open Finset SimpleGraph
namespace FracDenom.Rings
open Direct

variable {V Ω : Type} {p k c d t L s : ℕ} [NeZero p] [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} {x y : V} [Fintype Ω] [DecidableEq Ω] (h : Ratio p k)
include h

theorem decoded_joint (f : Fold (graph p k F) Ω (k*t)) (hn : Fintype.card Ω = p*t)
    (z : RangeForces F x y c d L) (hd : 0 < d) (hr : c.Coprime d) :
    (read f x ∩ read f y).card * d = c*t := by
  obtain ⟨P,g,hP,he⟩ := restrict h f hn z.connected
  rw [← he,← he,← map_inter,card_map]
  by_cases ht : 0 < t
  · exact (z.exact hd hr ht _).mp ⟨P,inferInstance,inferInstance,g,
      by rw [Fintype.card_coe,hP],fun _ => rfl⟩
  · have := g.joint_le x y
    rw [Fold.joint] at this
    simp [show (g.colors x ∩ g.colors y).card = 0 by omega,show t = 0 by omega]

theorem left_moves (z : RangeForces F x y 1 1 L) (hl : s ≤ k*L) :
    Moves (graph p k F) (X p k x) (X p k y) s (extra p k s) (s/k) := by
  let t := s/k
  have ht : t ≤ L :=
    le_of_mul_le_mul_left ((Nat.mul_div_le s k).trans hl) h.den
  have hs : t ≤ s := Nat.div_le_self _ _
  apply Moves.of_distances
  intro r hr
  have ho : pairCount F x y t (3*t+1) (t-r) := by
    by_cases ha : 0 < t
    · exact z.box t ha ht _ (fun _ => Nat.sub_le ..)
    · obtain ⟨A,i,hn,⟨f⟩⟩ := HasFold.zero F 1
      classical
      rw [show t = 0 by omega]
      exact ⟨A,i,inferInstance,f,hn,fun _ => (Nat.eq_zero_of_le_zero (f.joint_le ..)).trans
        (Nat.zero_sub r).symm⟩
  obtain ⟨A,i,j,f,hn,he⟩ := ho
  obtain ⟨m,hm⟩ := extra_balanced h s
  obtain ⟨g,hg⟩ := lift_left h hm hs f hn
  refine ⟨s-r,by omega,_,inferInstance,inferInstance,g,Fintype.card_fin _,fun _ => ?_⟩
  change g.joint _ (X p k y) = s-r
  have he' : f.joint x y = t-r := he ()
  rw [hg,he']
  omega

theorem main_slider (z : RangeForces F x y 1 1 L) (hL : 0 < L) :
    Slider p k L (fun s => s/k) (graph p k F) (X p k x) (X p k y) := by
  have e := curve h z.connected z.degree (A := fun s => 1 ∣ s)
    ⟨1,one_dvd _,one_pos⟩ (fun t => (z.folds one_pos (by decide) hL t).eq)
  have hb := DegLE.of_le (Nat.sub_le ..) e.degree
  refine ⟨fun he => z.distinct (congrArg Prod.fst he),e.connected,
    DegLE.of_le (by omega) hb,hb _,hb _,covered_graph p k F,?_,?_,fun _ _ => left_moves h z⟩
  · intro s
    rw [← foldPrice.le,e.at_order]; simp
  · intro Ω i j t f hn
    have he := decoded_joint h f hn z one_pos (by decide)
    rw [← Fold.joint_full,left_overlap h f hn z.connected,Nat.sub_mul]
    have := Nat.mul_le_mul_right t h.den
    omega

end FracDenom.Rings
