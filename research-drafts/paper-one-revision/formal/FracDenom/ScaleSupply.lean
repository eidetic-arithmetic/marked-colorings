/-
Constant tests at two scales. At the smallest scale a two-edge
path gives one unit. A strong join gives two. A shift of that
join gives three and a series composition gives zero.
-/
import FracDenom.BalancePath

open SimpleGraph
namespace FracDenom.Balance
open Halves Seam Excess Dyad

abbrev single : SimpleGraph (Fin 3) := edge 2 1 ⊔ edge 0 2

theorem single_tile : Tile (n := 1) single := by
  simpa only [bot_sup_eq] using series_tile

theorem single_thin : Thin (n := 1) single := by
  refine ⟨by simp only [single,sup_adj,edge_adj]; decide,fun i => ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

theorem single_rule : Makes 1 0 1 1 := by
  intro V _ G u v ho e
  refine ⟨Plus V 1,inferInstance,graph G e (n := 1) single,old V 1,?_,?_,
    single_tile.base ho e,single_thin.budget e,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rw [Fintype.card_sum,Fintype.card_fin]
  intro Ω _ _ k m hn hk
  simp only [mul_zero,mul_one,add_zero] at hn hk ⊢
  have hu : Fintype.card Ω = 2*k+2*m := by omega
  constructor
  · intro F hF
    have r := Seam.right hF
    have a : apart (F (.inl u)) (F (.inr 0)) :=
      r (show single.Adj 0 2 by simp only [single,sup_adj,edge_adj]; decide)
    have b : apart (F (.inr 0)) (F (.inl v)) :=
      r (show single.Adj 2 1 by simp only [single,sup_adj,edge_adj]; decide)
    have h := (short hu _ _).mpr ⟨_,a,b⟩
    unfold near at h
    exact ⟨Seam.left hF,show m ≤ meet (F (.inl u)) (F (.inl v)) by omega⟩
  intro F hF eF
  obtain ⟨P,a,b⟩ := (short hu (F u) (F v)).mp (by unfold near; omega)
  let T := ![F u,F v,P]
  have h : Valid single apart T := by
    intro i j g
    rw [single,sup_adj,edge_adj,edge_adj] at g
    rcases g with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact b
    · exact sym _ _ b
    · exact a
    exact sym _ _ a
  exact ⟨paste F T,Seam.join e rfl rfl hF h,fun _ => rfl⟩

def unitFee (s : ℕ) := if s = 1 then 8 else 1673

class Supply (s : ℕ) : Prop where
  constants : ∀ {c : ℕ}, c ≤ 3*s → Makes s 0 c (unitFee s - 1)

theorem enlarge {a x n m : ℕ} (h : Makes a 0 x n) (e : n ≤ m) : Makes a 0 x m := by
  intro V _ G u v ho f
  obtain ⟨W,i,H,g,t⟩ := h G ho f
  exact ⟨W,i,H,g,{ t with cost := t.cost.trans (Nat.add_le_add_left e _) }⟩

instance smallSupply : Supply 1 where
  constants := by
    intro c hc V _ G u v ho e
    have p : Makes 1 0 2 4 := makes_base
    rcases show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega with rfl | rfl | rfl | rfl
    · exact enlarge (m := 7) (single_rule.series p (by decide) (by decide) rfl) (by decide) G ho e
    · exact enlarge (m := 7) single_rule (by decide) G ho e
    · exact enlarge (m := 7) p (by decide) G ho e
    exact p.shift G ho e

theorem constants {c : ℕ} (hc : c ≤ 96) : Makes 32 0 c 1672 :=
  (reduced_count (s := 1) (r := 0) (t := 3) (by decide) (by decide)
    (by decide) 3 (by decide) hc).compile

instance largeSupply : Supply 32 where
  constants := constants

theorem unitFee_le (s : ℕ) : 3 ≤ unitFee s := by unfold unitFee; split <;> decide

end FracDenom.Balance
