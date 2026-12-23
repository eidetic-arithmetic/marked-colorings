/-
An ear of sufficient length is free at every feasible fold.
This holds for the opened and closed rim alike.
-/
import FracDenom.SpokeOpen
import FracDenom.EarOutput

open Finset SimpleGraph
namespace FracDenom.Spokes
open Excess
open Ladder (Trip)

variable {V W : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    {a c : W} {u v : V} {n m b k d : ℕ}

theorem detour (hn : 2*(2*m+b) ≤ n+1) (hk : k ≤ (2*m+b)*d)
    (h : HasFold H k (2*k+d)) (a c : W) :
    HasFold (Ear.graph H a c n) k (2*k+d) := by
  classical
  obtain ⟨Ω,t,he,⟨F⟩⟩ := h
  let f (x) : State Ω k := ⟨F.colors x,F.size x⟩
  have hp : Trip apart (n+1) (f a) (f c) := by
    rw [criterion he]
    apply le_trans _ (hk.trans (Nat.mul_le_mul_right d (by omega)))
    unfold charge
    split
    · exact (card_le_card sdiff_subset).trans_eq (f a).property
    exact (card_le_card inter_subset_left).trans_eq (f a).property
  obtain ⟨p,ha,hc,hs⟩ := hp
  let g : Ear.Vertex W n → State Ω k := Sum.elim f (fun i => p (i.val+1))
  have hg (i) (hi : i ≤ n+1) : g (Ear.row a c n i) = p i := by
    by_cases hz : i = 0
    · subst i; rw [Ear.start]; exact ha.symm
    by_cases hu : i ≤ n
    · rw [Ear.at_interior (by omega) hu]
      change p (i-1+1) = _
      rw [Nat.sub_add_cancel (by omega)]
    rw [show i = n+1 by omega,Ear.finish]
    exact hc.symm
  refine ⟨Ω,t,he,⟨⟨fun x => (g x).val,fun x => (g x).property,?_⟩⟩⟩
  intro i j e
  rcases Ear.kinds e with ⟨x,y,h,rfl,rfl⟩|⟨l,hl,h⟩
  · exact F.separate h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [hg _ (by omega),hg _ (by omega)]
  · exact hs l (by omega)
  exact Disjoint.symm (hs l (by omega))

theorem equivalence (e : G.Adj u v) (hm : 0 < m) (hn : 2*(2*m+b) ≤ n+1)
    (hh : ∀ k p, HasFold H k p ↔ HasFold (graph G m b) k p)
    (a c : W) (k p : ℕ) :
    HasFold (Ear.graph H a c n) k p ↔ HasFold (graph G m b) k p := by
  constructor
  · rintro ⟨Ω,t,he,⟨F⟩⟩
    exact (hh _ _).mp ⟨Ω,t,he,⟨F.pull Sum.inl (fun _ _ h => (Ear.includeOld H a c n).map_adj h)⟩⟩
  intro h
  obtain ⟨d,rfl,hk,_⟩ := fitted hm e h
  exact detour hn hk ((hh _ _).mpr h) a c

variable [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

theorem by_fold (h : ∀ k p, HasFold H k p → HasFold G k p) :
    fracChromaticNumber G ≤ fracChromaticNumber H := by
  obtain ⟨k,hk,⟨p,hf,he⟩,_⟩ := small_tight_fold H
  exact ((h _ _ hf).ratio hk).trans_eq
    (by rw [he,mul_div_cancel_right₀ _ (by positivity : (k:ℝ) ≠ 0)])

variable [Fintype G.edgeSet]

theorem detour_price (e : G.Adj u v) (hm : 0 < m) (hn : 2*(2*m+b) ≤ n+1)
    (hh : ∀ k p, HasFold H k p ↔ HasFold (graph G m b) k p) (a c : W) :
    fracChromaticNumber (Ear.graph H a c n) = fracChromaticNumber (graph G m b) := by
  have hf := equivalence e hm hn hh a c
  exact le_antisymm (by_fold (fun k p => (hf k p).mpr)) (by_fold (fun k p => (hf k p).mp))

end FracDenom.Spokes
