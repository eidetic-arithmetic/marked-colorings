/-
Opening a route gives the same test on the original names
as omitting that route entirely.
-/
import FracDenom.SpokeSwitch

open SimpleGraph
namespace FracDenom.Spokes
open Excess
open Ladder (Trip)

variable {V Ω : Type} {G H : SimpleGraph V} {m b d k : ℕ} {l : H.edgeSet}
    [Fintype Ω] [DecidableEq Ω] {A : State Ω k} {B : V → State Ω k}

theorem Excludes.read (he : Excludes G l) (hm : 0 < m) (hb : 0 < b)
    (hn : Fintype.card Ω = 2*k+d) (F : Fold (opened m b l) Ω k) :
    ∃ (A : State Ω k) (B : V → State Ω k), Fits G m b d A B ∧
      F.colors hub = A.val ∧ ∀ i, F.colors (old i) = (B i).val := by
  let R := roads H m b
  let f (x : R.Site) : State Ω k := ⟨F.colors x,F.size x⟩
  let A := f hub
  let B := fun i => f (old i)
  have h (u : Route H) (hu : u ≠ .inr l) :
      Trip apart (R.len u) (f (.inl (R.src u))) (f (.inl (R.dst u))) :=
    ⟨fun j => f (R.pt u j),congrArg f (R.start _),congrArg f (R.finish _),
      fun j hj => F.separate (intact hb hu j hj)⟩
  refine ⟨A,B,⟨fun i => (row (G := H) (b := b) hm hn A B i).mp
    (h (.inl i) (by simp)),?_⟩,rfl,fun _ => rfl⟩
  intro i j e
  obtain ⟨hi,hl⟩ := (he i j).mp e
  let u : H.edgeSet := ⟨s(i,j),hi⟩
  rw [← on_edge (B := B) u (show s(i,j) = u.val from rfl)]
  exact (path (m := m) (b := b) hn u _ _).mp
    (h (.inr u) (fun h' => hl (congrArg Subtype.val (Sum.inr.inj h'))))

theorem Excludes.write (he : Excludes G l) (hm : 0 < m) (hb : 0 < b)
    (hn : Fintype.card Ω = 2*k+d) (h : Fits G m b d A B) :
    ∃ F : Fold (opened m b l) Ω k, F.colors hub = A.val ∧ ∀ i, F.colors (old i) = (B i).val := by
  let R := roads H m b
  have hh (e : Route H) (hx : e ≠ .inr l) :
      Trip apart (R.len e) (root A B (R.src e)) (root A B (R.dst e)) := by
    rcases e with i|e
    · exact (row (G := H) (b := b) hm hn A B i).mpr (h.near i)
    have hh : G.Adj (Stretch.left e) (Stretch.right e) := by
      apply (he _ _).mpr
      rw [Stretch.pair]
      exact ⟨Stretch.edge e,fun h => hx (congrArg _ (Subtype.ext h))⟩
    exact (path (m := m) (b := b) hn e _ _).mpr (h.overlap hh)
  have hl : opened m b l ≤ R.graph := fun _ _ e => (deleteEdges_adj.mp e).1
  have hi : 1 < R.len (.inr l) := show 1 < 2*b+1 by omega
  obtain ⟨f,hf,hg⟩ := R.opening sym (total hn) hl hi (missing m b l) (root A B) hh
  exact ⟨⟨fun i => (f i).val,fun i => (f i).property,fun _ _ e => hf e⟩,
    congrArg Subtype.val (hg none),fun i => congrArg Subtype.val (hg (some i))⟩

variable {i j : V}

omit [Fintype Ω] [DecidableEq Ω] in
theorem Excludes.equivalent (he : Excludes G l) (hm : 0 < m) (hb : 0 < b)
    (e : G.Adj i j) (k n : ℕ) :
    HasFold (opened m b l) k n ↔ HasFold (graph G m b) k n := by
  classical
  have hi := intact (m := m) (l := l) (f := Sum.inl i) hb (by simp)
    0 (Nat.succ_pos _)
  constructor
  · intro h
    have hle := Two.edge_lower hi h
    obtain ⟨Ω,t,hn,⟨F⟩⟩ := h
    have hp := hn.trans (Nat.add_sub_of_le hle).symm
    obtain ⟨A,B,hf,_⟩ := he.read hm hb hp F
    obtain ⟨T,_⟩ := hf.fill hm hp
    exact ⟨_,t,hn,⟨T⟩⟩
  intro h
  obtain ⟨d,rfl,_⟩ := fitted hm e h
  obtain ⟨U,i,hn,⟨F⟩⟩ := h
  obtain ⟨T,_⟩ := he.write hm hb hn (Spokes.read hm hn F)
  exact ⟨_,i,hn,⟨T⟩⟩

end FracDenom.Spokes
