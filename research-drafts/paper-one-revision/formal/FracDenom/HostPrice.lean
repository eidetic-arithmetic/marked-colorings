/-
A quadratic cost for universal hosts already follows from single-pair
observations at scale one. A setting of the host can select any spanning
subgraph. There is no planarity or locality requirement in the lower bound.
-/
import FracDenom.BoardSwitches

namespace FracDenom.Board
open SimpleGraph Finset

variable {U W X Y : Type}

/-- A pair can receive the same ordinary color. -/
def CanAgree (G : SimpleGraph U) (x y : U) : Prop :=
  ∃ f : Fold G (Fin 3) 1, f.colors x = f.colors y

/-- Every input has a setting giving the right answers to all pair probes. -/
def Host (K : SimpleGraph W) (m : U → W) : Prop :=
  ∀ G : SimpleGraph U, ∃ H : SimpleGraph W, H ≤ K ∧
    ∀ x y, CanAgree H (m x) (m y) ↔ CanAgree G x y

def bipartite (T : Set (X × Y)) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y => (x,y) ∈ T
    | .inr y, .inl x => (x,y) ∈ T
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

lemma probe (T : Set (X × Y)) (x : X) (y : Y) :
    CanAgree (bipartite T) (.inl x) (.inr y) ↔ (x,y) ∉ T := by
  classical
  constructor
  · rintro ⟨f,h⟩ ht
    have hd := f.separate (show (bipartite T).Adj (.inl x) (.inr y) from ht)
    rw [h,disjoint_self] at hd
    have hh := f.size (.inr y)
    simp [hd] at hh
  · intro h
    let c : X ⊕ Y → Fin 3
      | .inl u => if u = x then 2 else 0
      | .inr v => if v = y then 2 else 1
    have hc : ∀ ⦃i j⦄, (bipartite T).Adj i j → c i ≠ c j := by
      rintro (u|v) (w|z) e
      · exact False.elim e
      · change (u,z) ∈ T at e
        simp only [c]
        split_ifs <;> first | decide | subst_vars; contradiction
      · change (w,v) ∈ T at e
        simp only [c]
        split_ifs <;> first | decide | subst_vars; contradiction
      · exact False.elim e
    refine ⟨⟨fun i => {c i}, fun _ => card_singleton _, ?_⟩,?_⟩
    · intro i j e
      exact disjoint_singleton.mpr (hc e)
    · simp [c]

/-- A fixed host must distinguish all bipartite graphs on the labels. -/
theorem Host.price [Fintype X] [Fintype Y] [Fintype W] {D : ℕ} {K : SimpleGraph W}
    {m : X ⊕ Y → W} (h : Host K m) (d : DegLE K D) :
    2 * (Fintype.card X * Fintype.card Y) ≤ Fintype.card W * D := by
  classical
  let _ : DecidableRel K.Adj := Classical.decRel _
  choose F hF hq using fun T : Set (X × Y) => h (bipartite T)
  have inj : Function.Injective F := by
    intro T T' ht
    ext ⟨x,y⟩
    apply not_iff_not.mp
    rw [← probe,← probe,← hq,← hq T',ht]
  let code (T : Set (X × Y)) : Set K.edgeSet := {e | e.val ∈ (F T).edgeSet}
  have hi : Function.Injective code := by
    intro T T' he
    apply inj
    apply edgeSet_injective
    ext e
    by_cases ha : e ∈ K.edgeSet
    · exact Set.ext_iff.mp he ⟨e,ha⟩
    · exact iff_of_false (fun h => ha (edgeSet_mono (hF T) h))
        (fun h => ha (edgeSet_mono (hF T') h))
  have co := Fintype.card_le_of_injective code hi
  rw [Fintype.card_set,Fintype.card_set,Fintype.card_prod,Nat.pow_le_pow_iff_right (by decide),
    K.card_edgeSet] at co
  calc
    _ ≤ 2 * K.edgeFinset.card := Nat.mul_le_mul_left _ co
    _ = ∑ w, K.degree w := K.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _w : W, D := sum_le_sum fun w _ => by rw [← K.ncard_neighborSet]; exact d w
    _ = _ := by simp

namespace Numbering
variable (R : Numbering U)

lemma sub {G J : SimpleGraph U} (h : G ≤ J) :
    R.tracks.network G ≤ R.tracks.network J := by
  rw [program,program _ J]
  apply sup_le_sup_left
  rintro _ _ ⟨w,e,a⟩
  exact ⟨w,h e,a⟩

theorem host : Host (R.tracks.network ⊤) R.tracks.tip := by
  intro G
  refine ⟨_,R.sub (G := G) le_top,fun x y => ?_⟩
  have n : Fintype.card (Fin 3) = 3*1 := by simp
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨g,e⟩ := R.tracks.restrict n (R.covers G) f
    rw [R.tracks.tip_eq n,R.tracks.tip_eq n] at h
    exact ⟨g,by rw [e,e,h]⟩
  · rintro ⟨g,h⟩
    obtain ⟨f,e⟩ := R.tracks.extend n g
    exact ⟨f,by rw [R.tracks.tip_eq n,R.tracks.tip_eq n,e,e,h]⟩

end Numbering
end FracDenom.Board
