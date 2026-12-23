/-
The period for scalar prices can be chosen small. A single
peeled summand, doubled to allow extension along old paths,
already has optimal density.
-/
import FracDenom.StretchRepeat

open Finset SimpleGraph
namespace FracDenom.Stretch
open Tables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r j l D : ℕ} {a : ℝ} {y z : Record Empty}

omit [Fintype V] in
theorem Model.bisect {S : Finset V} (C : Excess.Core G S r) (o : C.sites)
    (hp : S.card ≤ 0+1) (hz : OnCore C Empty.elim (period r 0) 0 z) :
    ∃ (j : ℕ) (x y : Record Empty), 0 < j ∧ j ≤ small r 0 ∧ j < period r 0 ∧
      z+z = x+y ∧ OnCore C Empty.elim (2*j) 0 x ∧
      OnCore C Empty.elim (2*(period r 0-j)) 0 y := by
  obtain ⟨v,hv,hc,he⟩ := encode C o _ (Nat.zero_le _) hz
  obtain ⟨hr,hw⟩ := dimensions C hp
  have ht : width r 0 * small r 0 < period r 0 := by
    apply lt_of_lt_of_le _ (buffer_le ..)
    unfold buffer
    have h := small_pos r 0
    exact Nat.lt_add_of_pos_left (by positivity)
  obtain ⟨j,u,hj,hb,hl,hu,ha,hd⟩ := Excess.split (unit C) (Nat.succ_pos _) hr hv
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hw) ht)
  have he' := decode C o (Empty.elim : Empty → C.sites) (plus ha ha)
  have hf' := decode C o (Empty.elim : Empty → C.sites) (plus hd hd)
  have hg := Nat.eq_zero_of_le_zero ((hu none).trans_eq hc)
  rw [Pi.add_apply,hg,zero_add,← two_mul] at he'
  rw [Pi.add_apply,Pi.sub_apply,hc,zero_tsub,zero_add,← two_mul] at hf'
  refine ⟨j,_,_,hj,hb,hl,?_,he',hf'⟩
  rw [← he,← map_add,← map_add,add_add_add_comm,add_tsub_cancel_of_le hu]

variable [Fintype G.edgeSet]

theorem bisect (hc : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r)
    (hz : Frame G Empty.elim (period r 0) 0 z) :
    ∃ (j : ℕ) (x y : Record Empty), 0 < j ∧ j ≤ small r 0 ∧ j < period r 0 ∧
      z+z = x+y ∧ Frame G Empty.elim (2*j) 0 x ∧
      Frame G Empty.elim (2*(period r 0-j)) 0 y := by
  obtain ⟨p⟩ := hc.nonempty
  obtain ⟨C⟩ := Excess.small hc hr (singleton_nonempty p)
  let o : C.sites := ⟨p,C.keep (mem_singleton_self _)⟩
  have he : ∀ i : Empty, (Empty.elim i : C.sites).val = Empty.elim i := fun i => i.elim
  have h := compress C (at_balance (period_even ..)) he hz
  obtain ⟨j,x,y,hj,hb,hl,hf,hx,hy⟩ := Model.bisect C o (by simp) h
  exact ⟨j,x,y,hj,hb,hl,hf,restore C o (at_balance (even_two_mul _)) he hx,
    restore C o (at_balance (even_two_mul _)) he hy⟩

theorem short (ha : CutRate G a) (hl : Two.Loop G l) (hc : G.Connected)
    (hr : G.edgeFinset.card + 1 ≤ Fintype.card V+r) :
    ∃ D : ℕ, 0 < D ∧ Even D ∧ D ≤ 2*small r 0 ∧ Step G a D := by
  obtain ⟨w,hw⟩ := leader hl (period r 0)
  obtain ⟨z,hz,he⟩ := hw.offer (Empty.elim : Empty → V)
  obtain ⟨j,x,y,hj,hb,hi,hf,hx,hy⟩ := bisect hc hr hz
  refine ⟨_,by positivity,even_two_mul j,Nat.mul_le_mul_left _ hb,x,hx,?_⟩
  have hh : (Across.size z:ℝ) = a*period r 0 := by
    rw [he,ha.unique (cut_rate hl hc hr hw)]
    exact (div_mul_cancel₀ _ (by exact_mod_cast (period_pos r 0).ne' : (period r 0:ℝ) ≠ 0)).symm
  have hm := congrArg (total Empty) hf
  rw [map_add,map_add] at hm
  have hs : (Across.size z:ℝ)+Across.size z = Across.size x+Across.size y := by exact_mod_cast hm
  obtain ⟨v,_,hv,he'⟩ := hx.count
  obtain ⟨u,_,hu,he''⟩ := hy.count
  rw [hh,he',he''] at hs
  rw [he']
  refine le_antisymm (ha.1 _ _ hv) ?_
  have hh' := ha.1 _ _ hu
  rw [Nat.cast_mul,Nat.cast_sub hi.le] at hh'
  rw [Nat.cast_mul]; norm_num at *
  linarith

end FracDenom.Stretch
