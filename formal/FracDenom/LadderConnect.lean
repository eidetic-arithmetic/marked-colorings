/-
A nontrivial cut of the original graph with at least two crossing
edges still has a crossing edge after losing any one corner.
-/
import FracDenom.LadderSurvive
import FracDenom.EarOutput

open SimpleGraph Finset
namespace FracDenom.Ladder
open Theta (Slots Assigned Port NoBridge Survives Ends TwoConnected)

variable {D : ℕ} {V : Type} {G : SimpleGraph V} {t : Slots V}

theorem spare_pin (hd : 0 < D) (x y : Pin D) : ∃ z, x ≠ z ∧ y ≠ z := by
  have h : ({x,y} : Finset (Pin D)).card < (univ : Finset (Pin D)).card := by
    rw [card_univ,card,order]
    have := card_insert_le x ({y} : Finset (Pin D))
    rw [card_singleton] at this
    nlinarith
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨z,fun e => hz (by simp [e]),fun e => hz (by simp [e])⟩

theorem connected_cell (hd : 0 < D) (G : SimpleGraph V) (t : Slots V)
    (v : V) (i j : Pin D) : (net D G t).Reachable (v,i) (v,j) := by
  obtain ⟨k,hk,hl⟩ := spare_pin hd i j
  let P := fun x => (block D).Reachable i x
  have hs (x y : Pin D) (e : (block D).Adj x y) : P x → P y := fun h => h.trans e.reachable
  have h := block_survives hd k P (fun x y _ _ e => ⟨hs x y e,hs y x e.symm⟩) i j hk hl
  exact Reachable.map (copy D G t v) (h.mp Reachable.rfl)

theorem connected (hd : 0 < D) (hc : G.Connected) (t : Slots V) :
    (net D G t).Connected := by
  obtain ⟨v⟩ := hc.nonempty
  refine @Connected.mk _ _ ?_ ⟨(v,default)⟩
  rintro ⟨a,i⟩ ⟨b,j⟩
  obtain ⟨w⟩ := hc.preconnected a b
  induction w generalizing i with
  | nil => exact connected_cell hd ..
  | @cons a c b e _ ih =>
    exact (connected_cell hd _ _ a i (corner D (t a c))).trans ((point_iff.mpr e).reachable.trans
      (ih (corner D (t c a))))

theorem every_cell (hd : 0 < D) (z : Site D V) (P : Site D V → Prop)
    (he : ∀ x y, x ≠ z → y ≠ z → (net D G t).Adj x y → (P x ↔ P y))
    (v : V) (i j : Pin D) (hi : (v,i) ≠ z) (hj : (v,j) ≠ z) : P (v,i) ↔ P (v,j) := by
  classical
  obtain ⟨k,hk,hl,hz⟩ : ∃ k, i ≠ k ∧ j ≠ k ∧ ∀ l, l ≠ k → (v,l) ≠ z := by
    by_cases a : v = z.1
    · exact ⟨z.2,fun h => hi (Prod.ext a h),fun h => hj (Prod.ext a h),
        fun _ hn e => hn (congrArg Prod.snd e)⟩
    obtain ⟨k,hk,hl⟩ := spare_pin hd i j
    exact ⟨k,hk,hl,fun _ _ e => a (congrArg Prod.fst e)⟩
  exact block_survives hd k (fun p => P (v,p))
    (fun _ _ ha hb e => he _ _ (hz _ ha) (hz _ hb) (local_iff.mpr e)) i j hk hl

theorem survives (hd : 0 < D) (h : NoBridge G) (ht : Assigned G t) : Survives (net D G t) := by
  classical
  intro z P he
  obtain ⟨b,hb⟩ : ∃ b, ∀ x y, G.Adj x y → point D t x y = z → x = z.1 ∧ y = b := by
    by_cases hex : ∃ b, G.Adj z.1 b ∧ point D t z.1 b = z
    · obtain ⟨b,ha,hb⟩ := hex
      refine ⟨b,fun x y e hy => ?_⟩
      have hx : x = z.1 := congrArg Prod.fst hy
      subst x
      exact ⟨rfl,ht _ _ _ e ha (corner_inj hd (congrArg Prod.snd (hy.trans hb.symm)))⟩
    · refine ⟨z.1,fun x y e hy => ?_⟩
      have hx : x = z.1 := congrArg Prod.fst hy
      subst x
      exact (hex ⟨_,e,hy⟩).elim
  obtain ⟨k,hk',_⟩ := spare_pin hd z.2 z.2
  have hk (x : V) : (x,k) ≠ z := fun e => hk' (congrArg Prod.snd e).symm
  let R (x : V) := P (x,k)
  have hc (x y : V) (e : G.Adj x y) (hn : ¬ Ends x y z.1 b) : R x → R y := by
    have hx : point D t x y ≠ z := fun e' => hn (Or.inl (hb x y e e'))
    have hy : point D t y x ≠ z := fun e' => hn (Or.inr (hb y x e.symm e').symm)
    exact ((every_cell hd z P he x _ _ (hk x) hx).trans ((he _ _ hx hy (point_iff.mpr e)).trans
      (every_cell hd z P he y _ _ hy (hk y)))).mp
  have hh := h z.1 b R hc
  rintro ⟨x,i⟩ ⟨y,j⟩ hx hy
  exact (every_cell hd z P he x i k hx (hk x)).trans
    ((show R x ↔ R y from ⟨hh x y,hh y x⟩).trans (every_cell hd z P he y k j (hk y) hy))

theorem robust [Fintype V] [Nonempty V] (hd : 0 < D) (h : NoBridge G) (ht : Assigned G t) :
    TwoConnected (net D G t) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hc := connected hd (h.connected v) t
  have ha : 3 ≤ Fintype.card (Site D V) := by
    rw [size,order]
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ Fintype.card_pos)
    nlinarith
  have hn : Nontrivial (Site D V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨ha,hc,fun z => ?_⟩
  obtain ⟨x,hx⟩ := hc.preconnected.exists_adj_of_nontrivial z
  exact (survives hd h ht).connected hx

end FracDenom.Ladder
