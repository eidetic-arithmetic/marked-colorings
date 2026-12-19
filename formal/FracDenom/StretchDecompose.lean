/-
Read a decomposition in the two coordinates back on the marks.
-/
import FracDenom.StretchTable

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables Excess

variable {V M : Type} [DecidableEq V] [Fintype M] {G : SimpleGraph V}
    {S : Finset V} {r D E d N : ℕ} {z : Record M}

namespace Model

variable (C : Core G S r) (o : C.sites) (a : M → C.sites)

def report : (Col C → ℕ) →+ Record M where
  toFun u := (load (weights C u) o,Tables.observe a (weights C u))
  map_zero' := Prod.ext (by simp [load,weights]) (by funext; simp [Tables.observe,weights])
  map_add' u v := by
    refine Prod.ext (by simp [load,weights,sum_add_distrib]) ?_
    funext; simp [Tables.observe,weights,sum_add_distrib]

theorem encode (hle : d ≤ D) (hz : OnCore C a D d z) :
    ∃ u : Col C → ℕ, Valid C D u ∧ u none = d ∧ report C o a u = z := by
  obtain ⟨w,hw,he,hf⟩ := hz
  let u : Col C → ℕ
    | none => d
    | some none => D-d
    | some (some (.inl A)) => w A
    | some (some (.inr i)) => C.len i*D - cost w (C.len i) (C.src i) (C.dst i)
  have hu : weights C u = w := rfl
  refine ⟨u,(rules C u o D).mpr ⟨Nat.add_sub_of_le hle,?_,?_⟩,rfl,Prod.ext (hw.same _) hf⟩
  · rw [hu,hw.same]; exact hw
  intro i
  rw [hu]; exact Nat.add_sub_of_le (he i)

theorem decode {u : Col C → ℕ} (hu : Valid C D u) :
    OnCore C a D (u none) (report C o a u) := by
  obtain ⟨_,hw,he⟩ := (rules C u o D).mp hu
  exact ⟨_,hw,fun i => (Nat.le_add_right ..).trans_eq (he i),rfl⟩

include o in
theorem divide (hp : S.card ≤ Fintype.card M+1) (hle : d ≤ D) (hz : OnCore C a D d z)
    (hg : E+N*period r (Fintype.card M) = D)
    (hb : buffer r (Fintype.card M) + small r (Fintype.card M)*d ≤ E) :
    ∃ y : Record M, ∃ f : Fin N → Record M,
      z = y + ∑ i, f i ∧ OnCore C a E d y ∧
      ∀ i, OnCore C a (period r (Fintype.card M)) 0 (f i) := by
  obtain ⟨u,hu,hc,he⟩ := encode C o a hle hz
  obtain ⟨hr,hw⟩ := dimensions C hp
  have hh : 0 < height r (Fintype.card M) := Nat.succ_pos _
  obtain ⟨w,f,hw',hf,hwv,hfv⟩ := blocks (unit C) hh hr hw (period_pos ..) period_dvd hu hg
    (o := none) (by rw [hc]; unfold buffer small at hb; omega)
  refine ⟨report C o a w,fun i => report C o a (f i),?_,?_,fun i => ?_⟩
  · rw [← he,hw',map_add,map_sum]
  · have h := decode C o a hwv
    rwa [hf,hc] at h
  have h := decode C o a (hfv i).2
  rwa [(hfv i).1] at h

end Model

variable [Fintype V] [Fintype G.edgeSet] {a : M → V}

theorem decompose (h : G.Connected) (hr : G.edgeFinset.card+1 ≤ Fintype.card V+r)
    (hd : d ≤ D) (hD : Moves D d) (hE : Moves E d) (hz : Frame G a D d z)
    (hg : E+N*period r (Fintype.card M) = D)
    (hb : buffer r (Fintype.card M) + small r (Fintype.card M)*d ≤ E) :
    ∃ y : Record M, ∃ f : Fin N → Record M,
      z = y + ∑ i, f i ∧ Frame G a E d y ∧
      ∀ i, Frame G a (period r (Fintype.card M)) 0 (f i) := by
  obtain ⟨p⟩ := h.nonempty
  let P := insert p (univ.image a)
  have hp : p ∈ P := mem_insert_self ..
  have hs : P.card ≤ Fintype.card M+1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)
  obtain ⟨C⟩ := Excess.small h hr (show P.Nonempty from ⟨p,hp⟩)
  let o : C.sites := ⟨p,C.keep hp⟩
  let b (i : M) : C.sites := ⟨a i,C.keep (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))⟩
  have he (i) : (b i).val = a i := rfl
  have hu := compress C hD he hz
  obtain ⟨y,f,hf,hy,hh⟩ := Model.divide C o b hs hd hu hg hb
  exact ⟨y,f,hf,restore C o hE he hy,fun i =>
    restore C o (at_balance (period_even r _)) he (hh i)⟩

end FracDenom.Stretch
