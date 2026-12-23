/-
Attach tight spacers behind one marked graph. At the free end
of the chain the next joint still has an unused degree budget.
-/
import FracDenom.GirthSpacer
import FracDenom.GirthWedge
import FracDenom.SeriesFold

open SimpleGraph Finset
namespace FracDenom.Girth
open Rings

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {x y a : V} {b c : W}
    {p k u v L g d N : ℕ}

structure Witness (p k u v L g d : ℕ) (G : SimpleGraph V) (x y a : V) : Prop
    extends Band p k u v L G x y where
  connected : G.Connected
  distinct : x ≠ y
  apart : ¬ G.Adj x y
  degree : DegLE G (2*d)
  localDegree : (G.neighborSet a).ncard ≤ d
  wide : g ≤ (G ⊔ edge x y).egirth

open Series
omit [Fintype V] [Fintype W] [DecidableEq V] in
theorem left_adj {z w : V} (h : (Series.graph G H a b).Adj (left V b z) (left V b w)) :
    G.Adj z w := by
  rcases h with h|h
  · exact map_adj_apply.mp h
  · obtain ⟨i,j,hij,h₁,h₂⟩ := (map_adj (right a b) _ _ _).mp h
    have hi : i = b := by by_contra e; exact apart _ _ e h₁.symm
    have hj : j = b := by by_contra e; exact apart _ _ e h₂.symm
    exact (hij.ne (hi.trans hj.symm)).elim

omit [Fintype V] [Fintype W] [DecidableEq V] in
theorem attach_wide (h : g ≤ (G ⊔ edge x y).egirth) (he : g ≤ H.egirth) (a : V) (b : W) :
    g ≤ (Series.graph G H a b ⊔ edge (left V b x) (left V b y)).egirth := by
  apply le_trans (wedge a b h he)
  apply egirth_anti
  refine sup_le (sup_le (le_sup_of_le_left (embed_mono _ le_sup_left)) le_sup_right) ?_
  intro i j hij
  rcases ((edge_adj ..).mp hij).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr
      ⟨Or.inl ⟨rfl,rfl⟩,fun e => hij.ne (congrArg _ e)⟩)))
  · exact Or.inl (map_adj_apply.mpr (Or.inr ((edge_adj ..).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,fun e => hij.ne (congrArg _ e)⟩)))

theorem Witness.attach (h : Witness p k u v L g d G x y a) (r : Spacer p k g d H b c) :
    Witness p k u v L g d (Series.graph G H a b) (left V b x) (left V b y) (right a b c) := by
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,Series.connected _ _ _ _ h.connected r.connected,
    (left V b).injective.ne h.distinct,(fun e => h.apart (left_adj e)),?_,?_,
    attach_wide h.wide r.wide _ _⟩
  · intro s
    rw [Series.price,h.price,max_eq_left]
    exact (r.price s).bound.trans (cost_bounds ..).1
  · intro Ω i j t f hf
    exact h.count (f.pull (left V b) (fun _ _ e => Or.inl (map_adj_apply.mpr e))) hf
  · intro f hf z
    rcases Series.cover a b z with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact tight_map h.tight (one ..) f hf i
    · exact tight_map r.tight (two ..) f hf i
  · intro s hs hl z hz
    obtain ⟨Ω,i,j,f,hn,hf⟩ := h.free s hs hl z hz
    have hh : HasFold H s (extra p k s) := (r.price s).pad
      ((cost_bounds p k v s).1.trans (cost_bounds p k v s).2)
    obtain ⟨l,hl⟩ := hh.prescribe hn b (f.size a)
    obtain ⟨q,hq,_⟩ := Series.combine f l hl.symm
    refine ⟨Ω,i,j,q,hn,fun t => ?_⟩
    change q.joint (left V b x) (left V b y) = z
    rw [Fold.joint,hq,hq]
    exact hf t
  · exact Series.degree h.degree (DegLE.of_le (by omega) r.degree)
      ((Nat.add_le_add h.localDegree (r.degree b)).trans_eq (two_mul _).symm)
  · rw [right_nbr r.apart.symm]
    exact le_trans Set.ncard_image_le (r.degree _)

def Built (p k u v L g d N : ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y a : V),
    Fintype.card V = N ∧ Witness p k u v L g d G x y a

omit [Fintype V] [DecidableEq V] in
theorem Built.chain (h : Built p k u v L g d N) (r : Spacer p k g d H b c) (t : ℕ) :
    Built p k u v L g d (N+t*(Fintype.card W-1)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    obtain ⟨V,i,j,G,x,y,a,hv,e⟩ := ih
    refine ⟨_,inferInstance,inferInstance,_,_,_,_,?_,e.attach r⟩
    have hw := Series.order (V := V) b
    have := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨b⟩)
    rw [Nat.succ_mul]
    omega

end FracDenom.Girth
