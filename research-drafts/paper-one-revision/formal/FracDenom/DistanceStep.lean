/-
A two-edge piece in which the number of exchanges available
at the ordinary price can be set separately at every fold.
-/
import FracDenom.DistanceLength
import FracDenom.ChangesRealize

open Finset SimpleGraph
namespace FracDenom.Distance
open Changes Swing Switch

variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {a b : W} {s p k e : ℕ} {A B : Finset Ω}
    {f : ℕ → ℕ}

structure Bar (p k : ℕ) (f : ℕ → ℕ) (G : SimpleGraph V) (x y : V) : Prop where
  connected : G.Connected
  distance : Length G x y (2*k)
  floor : ∀ ⦃s n⦄, HasFold G s n → ordinary p s ≤ n
  named : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s e : ℕ}
    {A B : Finset Ω}, A.card = s → B.card = s → Fintype.card Ω = ordinary p s + e →
    (PairSets G x y s A B ↔ Close A B (s-f s + k*e))

def ExistsBar (p k : ℕ) (f : ℕ → ℕ) :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x y : V), Bar p k f G x y

theorem first (hf : Line p f) : ExistsBar p 1 f := by
  classical
  let a := marks (0 : Fin 3) (Fin.last 2)
  have ha : Function.Injective a := marks_inj (by decide)
  have hh : Schedule p f (fun _ => 0) :=
    ⟨hf.pos,fun s => by simpa using hf.bound s,hf.next,by simp⟩
  obtain ⟨W,iw,H,u,v,h⟩ := hh.build
  let b := marks u v
  have hb : Function.Injective b := marks_inj h.distinct
  let K := Paste.graph (pathGraph 3) H ha b
  let j := Paste.left (Fin 3) b
  have hl : Law K (j 0) (j (Fin.last 2)) (table p f (fun _ => 0)) := by
    intro s z n
    refine (paste_pair ha hb).trans ?_
    change pairCount (pathGraph 3) 0 (Fin.last 2) s n z ∧ pairCount H u v s n z ↔ _
    rw [lower_path,h.law]
    dsimp only [table,ordinary]
    omega
  refine ⟨_,inferInstance,K,j 0,j (Fin.last 2),
    Paste.connected ha hb (connected_pathGraph_add_one 2) h.connected,
    pair (j.injective.ne (by decide)) hl.missing (j 1) ?_ ?_,?_,?_⟩
  · exact (Paste.one (pathGraph 3) H ha b).map_adj (show (pathGraph 3).Adj 0 1 by decide)
  · exact (Paste.one (pathGraph 3) H ha b).map_adj
      (show (pathGraph 3).Adj 1 (Fin.last 2) by decide)
  · intro s n hn
    exact (h.price s).symm.trans_le (hasFold_pull (Paste.two (pathGraph 3) H ha b) hn).bound
  intro Ω i d s e A B hA hB hn
  rw [hl.named hA hB,hn,table,penalty,one_mul]
  have hc := card_sdiff_add_card_inter A B
  have := hf.bound s
  unfold Close
  omega

variable [DecidableEq W]

theorem glued :
    PairSets (Series.graph G H y a) (Series.left V a x) (Series.right y a b) s A B ↔
    ∃ C, C.card = s ∧ PairSets G x y s A C ∧ PairSets H a b s C B := by
  constructor
  · rintro ⟨F,hx,hb⟩
    refine ⟨_,F.size (Series.left V a y),
      ⟨F.pull _ (fun _ _ h => (Series.one G H y a).map_adj h),hx,rfl⟩,
      F.pull _ (fun _ _ h => (Series.two G H y a).map_adj h),?_,hb⟩
    exact congrArg F.colors (Series.meet y a)
  rintro ⟨C,_,⟨F,hx,hy⟩,⟨L,ha,hb⟩⟩
  obtain ⟨U,hu,hv⟩ := Series.combine F L (hy.trans ha.symm)
  exact ⟨U,(hu _).trans hx,(hv _).trans hb⟩

end FracDenom.Distance
