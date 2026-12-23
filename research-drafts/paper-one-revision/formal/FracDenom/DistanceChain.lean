/-
Composition in series adds the exchange allowances. A final
disjointness edge converts the lower test to an upper test.
-/
import FracDenom.DistanceStep

open Finset SimpleGraph
namespace FracDenom.Distance
open Changes Switch

variable {V Ω : Type} {G : SimpleGraph V} {x y : V} {s p k e : ℕ}
    {A B : Finset Ω} {f : ℕ → ℕ}

theorem ExistsBar.next (h : ExistsBar p k f) (hp : 0 < p) :
    ExistsBar p (k+1) f := by
  classical
  obtain ⟨V,i,G,x,y,h⟩ := h
  have hi : Line p id := ⟨hp,fun _ => le_rfl,fun _ _ => rfl⟩
  obtain ⟨W,j,H,a,b,u⟩ := first hi
  refine ⟨_,inferInstance,Series.graph G H y a,Series.left V a x,Series.right y a b,
    Series.connected G H y a h.connected u.connected,
    by rw [Nat.mul_succ];exact h.distance.series u.distance,
    fun _ _ hn => h.floor (hasFold_pull (Series.one G H y a) hn),?_⟩
  intro Ω l m s e A B hA hB hn
  rw [glued,Nat.succ_mul,← add_assoc]
  constructor
  · rintro ⟨C,hC,hg,hh⟩
    apply ((h.named hA hC hn).mp hg).chain
    simpa using (u.named hC hB hn).mp hh
  intro he
  obtain ⟨C,hC,ha,hb,_⟩ := middle hA hB he
  exact ⟨C,hC,(h.named hA hC hn).mpr ha,(u.named hC hB hn).mpr (by simpa)⟩

theorem chain (h : Line p f) (hk : 0 < k) : ExistsBar p k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact first h
    | succ k => exact (ih (by omega)).next h.pos

theorem disjoint_iff (hA : A.card = s) (hB : B.card = s) :
    PairSets (⊤ : SimpleGraph Bool) false true s A B ↔ Disjoint A B := by
  constructor
  · rintro ⟨g,rfl,rfl⟩
    exact g.separate (by decide)
  intro h
  let F : Bool → Finset Ω := fun b => if b then B else A
  refine ⟨⟨F,?_,?_⟩,rfl,rfl⟩
  · rintro (_ | _) <;> assumption
  rintro (_ | _) (_ | _) he
  · exact (he.ne rfl).elim
  · exact h
  · exact h.symm
  exact (he.ne rfl).elim

structure OddBar (p k : ℕ) (f : ℕ → ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  connected : G.Connected
  distance : Length G x y (2*k+1)
  named : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s e : ℕ}
    {A B : Finset Ω}, A.card = s → B.card = s → Fintype.card Ω = ordinary p s + e →
    (PairSets G x y s A B ↔ (A ∩ B).card ≤ s-f s+k*e)

theorem odd_chain (h : Line p f) (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), OddBar p k f G x y := by
  classical
  obtain ⟨V,i,G,x,y,g⟩ := chain h hk
  let H : SimpleGraph Bool := ⊤
  refine ⟨_,inferInstance,Series.graph G H y false,Series.left V false x,Series.right y false true,
    Series.connected G H y false g.connected connected_top,
    g.distance.series (single (show H.Adj false true by decide)),?_⟩
  intro Ω j l s e A B ha hb hn
  rw [glued]
  constructor
  · rintro ⟨C,hc,hg,hh⟩
    have hd := (disjoint_iff hc hb).mp hh
    have he := ((g.named ha hc hn).mp hg).loss B
    rwa [inter_comm B A,inter_comm B C,disjoint_iff_inter_eq_empty.mp hd,card_empty,zero_add] at he
  intro ht
  have hr : 3*s ≤ Fintype.card Ω := by rw [hn,ordinary]; omega
  obtain ⟨C,hc,he,hk⟩ := adjust (z := 0) (d := s-f s+k*e) ha hb hr
    (Nat.zero_le _) (by simpa using ht) (Nat.zero_le _)
  exact ⟨C,hc,(g.named ha hc hn).mpr hk,
    (disjoint_iff hc hb).mpr (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp he))⟩

end FracDenom.Distance
