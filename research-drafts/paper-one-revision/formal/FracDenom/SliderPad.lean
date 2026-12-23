/-
Exact order without vertices of excess coverage. Each extra segment
is a circle with at most p duplicated vertices and changes no prices.
-/
import FracDenom.Slider

open SimpleGraph
namespace FracDenom.Rings
variable {p k L m : ℕ} [NeZero p] (h : Ratio p k)
include h

theorem short_pad (L : ℕ) (hm : m < p) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (b y : W),
      Fintype.card W = p+m+1 ∧ Slider p k L (fun _ => 0) H b y := by
  let G := Twins.graph (circle p k) 0 (m+1)
  let x : ZMod p ⊕ Fin (m+1) := Sum.inl 0
  let y : ZMod p ⊕ Fin (m+1) := Sum.inr 0
  have he : Fintype.card (ZMod p ⊕ Fin (m+1)) = p+m+1 := by
    rw [Fintype.card_sum,Fintype.card_fin,ZMod.card,add_assoc]
  have hb : DegLE G (15*p) := by
    intro z
    apply le_trans (Set.ncard_le_card _)
    rw [Nat.card_eq_fintype_card,he]
    omega
  have hi := h.room
  refine ⟨_,inferInstance,inferInstance,G,x,y,he,by simp [x,y],Twins.connected (connected h)
    (jump h 0 le_rfl (by omega)) _,DegLE.of_le (by omega) hb,hb _,hb _,
    Duplicate.covered_many _ _ _,fun s => hasFold_pull ⟨Twins.collapse _ _,fun a => a⟩
      (circle_fold h s),?_,?_⟩
  · intro Ω i j t f hn
    let g : Fold (circle p k) Ω (k*t) := f.pull Sum.inl (fun _ _ a => a)
    obtain ⟨c,hc⟩ := decode h g hn
    exact (hc.copy h 0 (f.size y) (fun _ a => f.separate a)).symm
  · intro s _ _
    obtain ⟨Ω,i,hn,⟨f⟩⟩ := (circle_fold h s).pad (show roundUp p k s ≤ extra p k s
      from Nat.le_add_right ..)
    classical
    let g : Fold G Ω s := f.pull (Twins.collapse _ _) (fun _ _ a => a)
    apply Moves.of_distances
    intro r hr
    refine ⟨s,by omega,Ω,i,inferInstance,g,hn,fun _ => ?_⟩
    exact g.joint_full.mpr rfl

theorem pad (L : ℕ) (hm : p ≤ m) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (b y : W),
      Fintype.card W = m+1 ∧ Slider p k L (fun _ => 0) H b y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h' : m < 2*p
    · have a := short_pad h (m := m-p) L (by omega)
      rwa [Nat.add_sub_of_le hm] at a
    have hp := h.den.trans h.lt
    obtain ⟨V,i,j,G,x,a,hV,hg⟩ := ih (m-p) (by omega) (by omega)
    obtain ⟨W,l,r,H,b,y,hW,hh⟩ := short_pad h L hp
    refine ⟨_,inferInstance,inferInstance,Series.graph G H a b,Series.left V b x,
      Series.right a b y,?_,hg.series hh⟩
    have := Series.order (V := V) b
    omega

end FracDenom.Rings
