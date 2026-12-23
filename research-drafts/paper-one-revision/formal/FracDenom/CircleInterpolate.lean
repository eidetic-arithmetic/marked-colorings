/-
Moving along the check circle adds t to a marked count at each step.
Every step has exchange distance at most t and equality is forced
by the difference between the counts at the two ends.
-/
import FracDenom.CircleAlign
import FracDenom.SwitchMetric

open Finset SimpleGraph
namespace FracDenom.Rings
open Switch

variable {V Ω : Type} {p k t j : ℕ} [NeZero p] [Fintype Ω] [DecidableEq Ω]
    {F : SimpleGraph V} {g : Fold (circle p k) Ω (k*t)} {c : Ω → ZMod p}

def Z (p : ℕ) (j : ℕ) (v : V) : Vertex V p := (v,2,-(j:ZMod p))

theorem Decodes.step (hc : Decodes g c) (i : ZMod p) :
    Close (g.colors i) (g.colors (i+1)) t := by
  apply (card_le_card _).trans (hc.size i).le
  intro o ho
  rw [mem_sdiff,hc.read,hc.read,mem_bins,mem_bins] at ho
  rw [mem_bins,mem_singleton]
  obtain ⟨⟨m,hm,he⟩,hn⟩ := And.intro (mem_arc.mp ho.1) ho.2
  cases m with
  | zero => simpa using he.symm
  | succ m =>
    exact (hn (mem_arc.mpr ⟨m,by omega,by rw [← he,Nat.cast_succ]; abel⟩)).elim

theorem Decodes.walk (hc : Decodes g c) (i : ZMod p) (d : ℕ) :
    Close (g.colors i) (g.colors (i+d)) (d*t) := by
  induction d with
  | zero => simp [Close]
  | succ d ih =>
    rw [Nat.cast_succ,← add_assoc,Nat.succ_mul]
    exact ih.chain (hc.step _)

variable (h : Ratio p k) (a : Fold (graph p k F) Ω (k*t)) (hn : Fintype.card Ω = p*t)
    (hc : F.Connected)

include h hn hc

theorem left_overlap (v w : V) :
    a.joint (X p k v) (X p k w) = (k-1)*t + (read a v ∩ read a w).card := by
  let E := a.colors (X p k v) \ read a v
  have hv : a.colors (X p k v) = E ∪ read a v :=
    (sdiff_union_of_subset (show read a v ⊆ a.colors (X p k v) from inter_subset_left)).symm
  have hw : a.colors (X p k w) = E ∪ read a w := by
    unfold E
    rw [common_left h a hn hc v w,sdiff_union_of_subset
      (show read a w ⊆ a.colors (X p k w) from inter_subset_left)]
  have hd : Disjoint E (read a v) := sdiff_disjoint
  have he := congrArg Finset.card hv
  rw [a.size,card_union_of_disjoint hd,check_size h a hn] at he
  have hx : (E ∪ read a v) ∩ (E ∪ read a w) = E ∪ (read a v ∩ read a w) := by
    ext; simp; tauto
  rw [Fold.joint,hv,hw,hx,card_union_of_disjoint (hd.mono_right inter_subset_left),
    Nat.sub_mul,one_mul]
  omega

theorem interpolate (v w : V) (hj : j < k) :
    a.joint (X p k v) (Z p j w) = j*t + (read a v ∩ read a w).card := by
  obtain ⟨c,hd⟩ := decode h (cut a w 2) hn
  have hx : a.colors (X p k w) = (cut a w 2).colors (left p k) :=
    hd.copy h _ (a.size _) (fun _ e => a.separate (Link.checkX w e).adj)
  have hy : a.colors (Y p w) = (cut a w 2).colors 0 :=
    hd.copy h _ (a.size _) (fun _ e => a.separate (Link.checkY w e).adj)
  have hl : Close (a.colors (X p k w)) (a.colors (Z p j w)) ((k-1-j)*t) := by
    rw [hx]
    have hp := hd.walk (left p k) (k-1-j)
    rw [show left p k + ↑(k-1-j) = -(j:ZMod p) by
      rw [left,Nat.cast_sub (by omega : j ≤ k-1)]; abel] at hp
    exact hp
  have hr : Close (a.colors (Z p j w)) (a.colors (Y p w)) (j*t) := by
    rw [hy]
    have hp := hd.walk (-(j:ZMod p)) j
    rw [neg_add_cancel] at hp
    exact hp
  have h1 := hl.loss (a.colors (X p k v))
  have h2 := hr.loss (a.colors (X p k v))
  rw [aligned h a hn hc v w] at h2
  have he := left_overlap h a hn hc v w
  rw [Fold.joint] at he ⊢
  rw [Nat.sub_mul] at h1
  have := Nat.mul_le_mul_right t (show j ≤ k-1 by omega)
  omega

end FracDenom.Rings
