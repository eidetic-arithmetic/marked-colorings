/-
A single finite product tests all implications. At zero spare names it reads the additive monoid.
-/
import FracDenom.IntegerLineList

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}

variable [Nonempty H] (h : Bounds c H)

theorem listed (x : ℕ × ℕ) (hx : x ∈ H) :
    HasFold (graph (layer h)) x.1 x.2 :=
  ⟨Fin x.2,inferInstance,Fintype.card_fin _,⟨Palettes.read (layer h) ⟨x,hx⟩⟩⟩

theorem test : HasFold (graph (layer h)) t n ↔ Entails H t n := by
  classical
  refine ⟨?_,fun e => e _ inferInstance _ (listed h)⟩
  rintro ⟨Ω,j,ho,⟨f⟩⟩ V _ G wh
  have hf (i : H) : Nonempty (Fold G (Fin i.val.2) i.val.1) := by
    obtain ⟨A,k,ha,⟨u⟩⟩ := wh _ i.property
    exact ⟨u.relabel (Fintype.equivFinOfCardEq ha)⟩
  let w (i) := (hf i).some
  let q : G →g graph (layer h) :=
    ⟨fun v i => ⟨(w i).colors v,(w i).size v⟩,fun e i => (w i).separate e⟩
  exact ⟨_,j,ho,⟨f.pull q (fun _ _ e => q.map_adj e)⟩⟩

theorem exact_iff : HasFold (graph (layer h)) u (c*u) ↔ u ∈ sums c H := by
  classical
  refine ⟨?_,stack (listed h)⟩
  rintro ⟨Ω,j,ho,⟨f⟩⟩
  have g : Fold (graph (layer h)) Ω (1*u) := by rwa [one_mul]
  obtain ⟨m,e,he,ha,-⟩ := Palettes.decompose h.ratio g ho
  rw [one_mul] at ha
  rw [← ha,amount]
  apply AddSubmonoid.sum_mem
  intro i _
  by_cases hm : m i = 0
  · rw [hm,zero_mul]; exact zero_mem _
  have hh : c*i.val.1 = i.val.2 := by simpa [Palettes.Exact,layer] using he i hm
  have hi : (layer h i).s ∈ sums c H :=
    AddSubmonoid.subset_closure (by
      change (i.val.1,c*i.val.1) ∈ H
      rw [hh]
      exact i.property)
  simpa only [smul_eq_mul] using (sums c H).nsmul_mem hi (m i)

theorem frame : Median.Frame c (graph (layer h)) := by
  classical
  have hc := h.high
  let : NeZero c := ⟨by omega⟩
  have hadj (a b : ZMod c) (e : a ≠ b) : (circle c 1).Adj a b := by
    apply Rings.adj_of_disjoint Nat.one_pos
    simpa [arc] using e
  have hn : (0 : ZMod c) ≠ ↑(1:ℕ) := by
    simpa only [Nat.cast_zero] using
      (mt (Rings.cast_eq (p := c) (n := 0) (m := 1) (by omega) (by omega)) (by decide))
  constructor
  · intro v
    obtain ⟨r,rfl⟩ := through h.ratio v
    exact ⟨_,(diagonal r).map_adj (hadj _ _ hn)⟩
  intro v w e
  obtain ⟨r,hv,hw⟩ := double h.ratio (P := layer h) e
  let j := Fintype.equivFinOfCardEq (ZMod.card c)
  exact ⟨fun k => diagonal r (j.symm k),j 0,j ↑(1:ℕ),j.injective.ne hn,
    by simpa using hv,by simpa using hw,
    fun k l hk => (diagonal r).map_adj (hadj _ _ (j.symm.injective.ne hk))⟩

end FracDenom.IntegerLine
