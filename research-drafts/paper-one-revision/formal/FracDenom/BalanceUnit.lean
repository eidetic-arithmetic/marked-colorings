/-
An upper test is a lower test on one new neighbor. The new edge
meets the other end, so the same five-neighbor bound holds.
-/
import FracDenom.ScaleSupply
import FracDenom.PetalChoose

open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open Seam Halves Excess Dyad

variable {V W : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
  {a b : V} {c : ℕ}

abbrev lastEdge : SimpleGraph (Fin 3) := edge 2 1

theorem last_thin : Thin (n := 1) lastEdge := by
  refine ⟨by rw [edge_adj]; decide,fun i => ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)

theorem last_budget (e : a ≠ b) {f : Plus V 1 ↪ W}
    (h : Budget (graph G e (n := 1) lastEdge) (.inl a) (.inr 0) H f) :
    Budget G a b H ((old V 1).trans f) := by
  have t := last_thin.budget (G := G) e
  have ha : lastEdge.neighborSet 0 = ∅ := by
    ext i
    simp only [mem_neighborSet, lastEdge,edge_adj,Set.mem_empty_iff_false]
    revert i
    decide
  have hu := common_degree G e (n := 1) lastEdge (zero (e := e))
  rw [ha,Set.ncard_empty,add_zero] at hu
  have he (i : V) (hi : a ≠ i) :
      deg H (f (.inl i)) ≤ deg (graph G e (n := 1) lastEdge) (.inl i) :=
    h.other _ (Sum.inl_injective.ne hi) (by simp)
  refine ⟨fun _ _ k => t.reflect (h.reflect k),?_,
    fun i hi hj => (he i hi).trans (t.other i hi hj),?_⟩
  · intro i
    by_cases hi : a = i
    · subst i
      exact (h.all _).trans (Nat.add_le_add_right hu _)
    exact (he i hi).trans (t.all i)
  intro w hw
  by_cases hh : ∃ j, f j = w
  · obtain ⟨(j|j),rfl⟩ := hh
    · exact (hw j rfl).elim
    exact (h.all _).trans (Nat.add_le_add_right (new_degree G e last_thin.degree j) _)
  exact h.new w (not_exists.mp hh)

def Checks (t : Option Test) (d : Bool) (m : ℕ) {Ω : Type} [DecidableEq Ω] {k : ℕ}
    (X Y : State Ω k) := ∀ s, t = some s → s.check d m X Y

structure Attach (scl : ℕ) [Fintype W] (G : SimpleGraph V) (a b : V) (t : Option Test)
    (H : SimpleGraph W) (f : V ↪ W) : Prop where
  order : 3 ≤ Fintype.card W
  cost : Fintype.card W ≤ Fintype.card V + unitFee scl
  layout : Preserve G a b H f
  degree : Budget G a b H f
  read : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : W → State Ω k, Valid H apart F →
    Valid G apart (F ∘ f) ∧ Checks t false m (F (f a)) (F (f b))
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m},
    Fintype.card Ω = (8*scl)*m → k = (3*scl)*m → ∀ F : V → State Ω k, Valid G apart F →
    Checks t true m (F a) (F b) → ∃ L : W → State Ω k, Valid H apart L ∧ ∀ i, L (f i) = F i

def CanAttach (scl : ℕ) (G : SimpleGraph V) (a b : V) (t : Option Test) :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (f : V ↪ W), Attach scl G a b t H f

theorem constant_reads [Fintype W] {f : V ↪ W} (h : Insert scl 0 c (unitFee scl - 1) G a b H f)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    (hn : Fintype.card Ω = (8*scl)*m) (hk : k = (3*scl)*m) : Dyad.Reads Ω k (c*m) G a b H f := by
  rw [mul_comm]
  exact h.reads Ω k m (by simpa [Nat.mul_comm m scl,mul_assoc] using hn) (by simpa [Nat.mul_comm m scl,mul_assoc] using hk)

variable (G) (ho : 3 ≤ Fintype.card V) (e : a ≠ b)
include ho e

theorem attach_none : CanAttach scl G a b none := by
  have fee := unitFee_le scl
  refine ⟨Plus V 3,inferInstance,graph G e (n := 3) path,old V 3,?_,?_,
    path_tile.base ho e,path_thin.budget e,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · intro Ω _ _ k m hn hk F hF
    exact ⟨Seam.left hF,by simp [Checks]⟩
  intro Ω _ _ k m hn hk F hF _
  obtain ⟨R,hR,ha,hb⟩ := path_fill hn hk (F a) (F b)
  exact ⟨paste F R,Seam.join e ha.symm hb.symm hF hR,fun _ => rfl⟩

variable [Supply scl]

theorem attach_low (hc : c ≤ (3*scl)) : CanAttach scl G a b (some (.low c)) := by
  obtain ⟨W,i,H,f,t⟩ := Supply.constants (s := scl) hc G ho e
  refine ⟨W,i,H,f,t.order,t.cost.trans (by omega),t.layout,t.degree,?_,?_⟩
  · intro Ω _ _ k m hn hk F hF
    obtain ⟨h,l⟩ := (constant_reads t hn hk).lower F hF
    refine ⟨h,?_⟩
    rintro s hs
    cases hs
    exact l
  intro Ω _ _ k m hn hk F hF h
  exact (constant_reads t hn hk).fill F hF (Eq.symm (h _ rfl))


theorem attach_high (hc : c ≤ (3*scl)) : CanAttach scl G a b (some (.high c)) := by
  have hp : 3 ≤ Fintype.card (Plus V 1) := by rw [Fintype.card_sum,Fintype.card_fin]; omega
  obtain ⟨W,i,H,f,t⟩ := Supply.constants (s := scl) (c := (3*scl)-c) (by omega)
    (graph G e (n := 1) lastEdge) hp (by simp : (Sum.inl a : Plus V 1) ≠ .inr 0)
  have tile : Tile (n := 1) (lastEdge ⊔ edge 0 2) := by
    simpa only [bot_sup_eq] using series_tile
  refine ⟨W,i,H,(old V 1).trans f,t.order,?_,tile.one (by decide) ho e t.layout,
    last_budget e t.degree,?_,?_⟩
  · have := unitFee_le scl
    have h := t.cost
    rw [Fintype.card_sum,Fintype.card_fin] at h
    omega
  · intro Ω _ _ k m hn hk F hF
    obtain ⟨h,l⟩ := (constant_reads t hn hk).lower F hF
    have d : apart (F (f (.inl b))) (F (f (.inr 0))) :=
      Seam.right h (show lastEdge.Adj 1 2 by rw [edge_adj]; decide)
    have z : meet (F (f (.inl a))) (F (f (.inl b))) +
        meet (F (f (.inl a))) (F (f (.inr 0))) ≤ k := room _ _ d
    refine ⟨Seam.left h,?_⟩
    rintro s hs
    cases hs
    change meet (F (f (.inl a))) (F (f (.inl b))) ≤ c*m
    have hh : (3*scl-c)*m+c*m = (3*scl)*m := by rw [← add_mul,Nat.sub_add_cancel hc]
    omega
  intro Ω _ _ k m hn hk F hF h
  have he : meet (F a) (F b) = c*m := h _ rfl
  have hh : (3*scl-c)*m+c*m = (3*scl)*m := by rw [← add_mul,Nat.sub_add_cancel hc]
  have hn' := hn
  have hk' := hk
  rw [mul_assoc] at hn' hk'
  rw [mul_assoc 3] at hh
  obtain ⟨Y,hY,hy⟩ := Petal.neighbor hn' hk' (F a) (F b) (v := (3*scl-c)*m)
    (by omega) (by omega)
  let R : Plus V 1 → State Ω k := Sum.elim F (fun _ => Y)
  have hv : Valid (graph G e (n := 1) lastEdge) apart R := by
    intro x y g
    rcases choices g with ⟨_,_,q,rfl,rfl⟩|⟨p,q,k,rfl,rfl⟩
    · exact hF q
    rw [edge_adj] at k
    rcases k.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Disjoint.symm hY
    exact hY
  obtain ⟨L,hL,hl⟩ := (constant_reads t hn hk).fill R hv hy
  exact ⟨L,hL,fun j => hl (.inl j)⟩

theorem attach_edge : CanAttach scl G a b (some .edge) := by
  obtain ⟨W,i,H,f,t⟩ := attach_high (scl := scl) G ho e (Nat.zero_le (3*scl))
  refine ⟨W,i,H,f,t.order,t.cost,t.layout,t.degree,?_,?_⟩
  · intro Ω _ _ k m hn hk L hL
    obtain ⟨r,h⟩ := t.read hn hk L hL
    have q : meet (L (f a)) (L (f b)) ≤ 0*m := h _ rfl
    refine ⟨r,?_⟩
    rintro s hs
    cases hs
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp
      (show meet _ _ = 0 by rw [zero_mul] at q; exact Nat.eq_zero_of_le_zero q))
  intro Ω _ _ k m hn hk F hF h
  have d : apart (F a) (F b) := h _ rfl
  apply t.fill hn hk F hF
  rintro s hs
  cases hs
  change meet (F a) (F b) = 0*m
  rw [meet,Finset.disjoint_iff_inter_eq_empty.mp d,Finset.card_empty,zero_mul]

omit e in
theorem Request.attach (r : Request V) (hr : r.limit scl) (hne : r.a ≠ r.b) :
    CanAttach scl G r.a r.b r.test := by
  rcases r with ⟨a,b,_|(_|c|c)⟩
  · exact attach_none G ho hne
  · exact attach_edge G ho hne
  · exact attach_low G ho hne (hr _ rfl)
  exact attach_high G ho hne (hr _ rfl)

end FracDenom.Balance
