/-
Lift all input symbols by a single injection. Every entry of the
rectangular matrix of intersections is preserved as a set.
-/
import FracDenom.CircleBlock
import FracDenom.CircleRestrict

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V Ω Λ : Type} {F : SimpleGraph V}
    {p k s t n d : ℕ} [NeZero p] {m : ZMod p → ℕ}

def X (p k : ℕ) (v : V) : Vertex V p := (v,0,left p k)
def Y (p : ℕ) (v : V) : Vertex V p := (v,1,2)

def Matches [DecidableEq Ω] [DecidableEq Λ]
    (f : Fold F Ω t) (g : Fold (graph p k F) Λ s) (e : Ω ↪ Λ) : Prop :=
  ∀ v w, g.colors (X p k v) ∩ g.colors (Y p w) = (f.colors v ∩ f.colors w).map e

variable [Fintype Ω] [DecidableEq Ω] {c : Ω → ZMod p}
    {P : Finset Ω} {C : V → Finset Ω} (h : Ratio p k)

section
variable (q : Stock m c P t d)
    (A B J : V → Fold (circle p k) Ω s)
    (hb : ∀ v, Block c P (C v) (C (parent F v)) t (A v) (B v) (J v))

def table (A B J : V → Fold (circle p k) Ω s) (x : Vertex V p) :=
  (![A x.1,B x.1,J x.1] x.2.1).colors x.2.2

include h q hb

lemma table_link (hd : ∀ ⦃v w⦄, F.Adj v w → Disjoint (C v) (C w))
    {x y : Vertex V p} (a : Link p k F x y) :
    Disjoint (table A B J x) (table A B J y) := by
  cases a with
  | inside v i a => exact (![A v,B v,J v] i).separate a
  | same v i hi a =>
    obtain ⟨_,_,hu,hv,-⟩ := (hb v).readings
    exact hu.outer_link h hv hi a
  | checkX v a =>
    change Disjoint ((A v).colors (left p k)) _
    rw [(hb v).left_eq]
    exact (J v).separate a
  | checkY v a =>
    change Disjoint ((B v).colors 2) _
    rw [(hb v).right_eq]
    exact (J v).separate a
  | extra v =>
    obtain ⟨_,_,hu,hv,he,-⟩ := (hb v).readings
    exact hv.conflict h q hu he
  | guide v _ =>
    obtain ⟨_,_,-,hu,-,hv⟩ := (hb v).readings
    obtain ⟨_,_,-,hw,-⟩ := (hb (parent F v)).readings
    exact hu.conflict h q hw hv
  | @outside v w _ i hi _ a =>
    obtain ⟨_,_,hu,-⟩ := (hb v).readings
    obtain ⟨_,_,hv,-⟩ := (hb w).readings
    exact hu.outer_link h hv hi a
  | @conflict v w e =>
    obtain ⟨_,_,hu,-⟩ := (hb v).readings
    obtain ⟨_,_,-,hv,-⟩ := (hb w).readings
    exact hu.conflict h q hv (hd e)

theorem assemble (hd : ∀ ⦃v w⦄, F.Adj v w → Disjoint (C v) (C w)) :
    ∃ f : Fold (graph p k F) Ω s, ∀ v w, f.colors (X p k v) ∩ f.colors (Y p w) = C v ∩ C w := by
  have hs (x) : (table A B J x).card = s := Fold.size _ _
  refine ⟨⟨table A B J,hs,?_⟩,fun v w => (hb v).pair h q (hb w)⟩
  intro x y e
  rcases (SimpleGraph.fromRel_adj ..).mp e with ⟨-,a|a⟩
  · exact table_link h q A B J hb hd a
  · exact (table_link h q A B J hb hd a).symm

end

include h

theorem lift (r : Balanced p k s t n d m) (hs : t ≤ s)
    (f : Fold F Ω t) (hn : Fintype.card Ω = 3*t+d) :
    ∃ (g : Fold (graph p k F) (Fin n) s) (e : Ω ↪ Fin n), Matches f g e := by
  obtain ⟨c,P,q⟩ := stock h r
  let a : Ω ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_coe,q.card,hn])
  let e : Ω ↪ Fin n := a.toEmbedding.trans (Function.Embedding.subtype _)
  let C (v) := (f.colors v).map e
  have hp (v) : C v ⊆ P := by
    intro o ho
    obtain ⟨x,-,rfl⟩ := mem_map.mp ho
    exact (a x).property
  have hc (v) : (C v).card = t := (card_map ..).trans (f.size v)
  have hd : ∀ ⦃v w⦄, F.Adj v w → Disjoint (C v) (C w) :=
    fun _ _ b => (disjoint_map _).mpr (f.separate b)
  choose A B J hj using fun v => prepare h q hs r (hp v) (hc v) (hc (parent F v))
  obtain ⟨g,hg⟩ := assemble h q A B J hj hd
  refine ⟨g,e,fun v w => ?_⟩
  rw [hg,map_inter]

omit [Fintype Ω] [DecidableEq Ω] in
theorem has_lift {r a : ℕ} (ha : a < p) (hr : p*r ≤ k*a)
    (hf : HasFold F t (3*t+spare a)) :
    HasFold (graph p k F) (k*t+r) (p*t+a) := by
  classical
  obtain ⟨Ω,i,hn,⟨f⟩⟩ := hf
  have hs : t ≤ k*t+r := (Nat.le_mul_of_pos_left t h.den).trans (Nat.le_add_right _ _)
  obtain ⟨g,-⟩ := lift h (Mechanical.balance h ha hr t) hs f hn
  exact ⟨_,inferInstance,Fintype.card_fin _,⟨g⟩⟩

end FracDenom.Rings
