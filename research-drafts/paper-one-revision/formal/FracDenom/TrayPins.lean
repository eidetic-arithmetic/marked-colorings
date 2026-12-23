/-
The endpoints lie in replaced blocks. They are exactly covered
even in untrimmed palettes, by the tightness of the blocks.
-/
import FracDenom.TrayPure
import FracDenom.BoardMargin

open Finset SimpleGraph
namespace FracDenom.Tray
open Branch Canopy

variable {V W : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem no_slack {v : V} (h : ∀ f : FracColoring G, f.weight = 3 → f.TightAt v) :
    NoSlack G 3 v := by
  classical
  intro s hs C hc hd
  let g (i : Fin (3*s)) := univ.filter fun w => i ∈ C w
  have he (u) : ∑ I ∈ univ.filter (fun I : Finset V => u ∈ I), hist g univ I = (C u).card := by
    rw [hist_filter]
    simp [g]
  let l : IntColoring G 3 s :=
    { w := hist g univ
      indep := by
        intro I hi
        obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
        obtain rfl : g o = I := (mem_filter.mp ho).2
        intro u hu w hw _ e
        exact disjoint_left.mp (hd e) (mem_filter.mp hu).2 (mem_filter.mp hw).2
      total := by rw [hist_total,card_univ,Fintype.card_fin]
      cover := fun u => (hc u).trans_eq (he u).symm }
  have hh := h (l.toFrac hs) (by rw [IntColoring.toFrac_weight]; norm_num)
  change (∑ I ∈ univ.filter (fun I : Finset V => v ∈ I), (hist g univ I:ℝ)/s) = 1 at hh
  rw [← sum_div,← Nat.cast_sum,he,div_eq_iff (by positivity),one_mul] at hh
  exact_mod_cast hh

def pinned (P : Panel W V) := ∀ A w,
  NoSlack (P.graph A) 3 (P.left w) ∧ NoSlack (P.graph A) 3 (P.right w)

theorem pins [Fintype W] [DecidableEq W] (K : Book W) {B : K.Site → Slot K.Site} {J : Blocks B}
    {d g : ℕ} (h : Machine K.full K.forest.core 3 1 (d+6) g B J) : pinned (K.panel J) := by
  intro A w
  constructor
  · exact no_slack fun f hf =>
      h.tight (F := K.stage A) f (by simpa) _ (K.forest.inside _)
  · exact no_slack fun f hf =>
      h.tight (F := K.stage A) f (by simpa) _ (K.forest.inside _)

theorem pinned_rule [Fintype W] {R : Rule W} {d t : ℕ} (h : Compiles d t R) (g : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (P : Panel W U),
      Fintype.card U ≤ price d g (2*Fintype.card W+3) t ∧ P.Realizes R (cap d) g ∧ pinned P := by
  classical
  obtain ⟨K,hk,hc,he⟩ := h
  have hr : Rings.Ratio 3 1 := ⟨by decide,by decide,by decide⟩
  have hb : Base K.full K.forest.core (d+6) g :=
    K.forest.base (frame Set.univ) (K.bounded hk) g
  obtain ⟨B,J,hd⟩ := build hr hb
  have heq : (fun _ => K.Good) = R := funext fun s => funext fun σ => propext (he s σ)
  rw [← heq]
  refine ⟨Hub B,inferInstance,inferInstance,K.panel J,?_,K.spec hd,pins K hd⟩
  apply hd.order.trans ((K.charge_le hk g).trans ?_)
  unfold price
  have := Nat.mul_le_mul_left (d+3) hc
  omega

end FracDenom.Tray
