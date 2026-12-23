/-
Place the four corners in cyclic order on the rays of the old
edges, padding with unused angles when the degree is below four.
-/
import FracDenom.ThetaCell

open SimpleGraph Finset
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

theorem rotate (a b c : Pt) : crossR a b c = crossR b c a := by unfold crossR; ring

structure Angles (θ : Port → ℝ) : Prop where
  mono : StrictMono θ
  range : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi

theorem Angles.quad {θ : Port → ℝ} (h : Angles θ) (c : Pt) {ε : ℝ} (hε : 0 < ε) :
    Quad (fun i => circlePt c ε (θ i)) := by
  have he (i j k : Port) (hij : i < j) (hjk : j < k) :
      0 < crossR (circlePt c ε (θ i)) (circlePt c ε (θ j)) (circlePt c ε (θ k)) :=
    crossR_circlePt_pos hε (h.mono hij) (h.mono hjk)
      (by linarith [(h.range i).1,(h.range k).2])
  intro i j hi hj
  have ha : ∀ i j : Port, j ≠ i → j ≠ i+1 →
      (i < i+1 ∧ i+1 < j) ∨ (i+1 < j ∧ j < i) ∨ (j < i ∧ i < i+1) := by decide
  rcases ha i j hi hj with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact he _ _ _ a b
  · rw [rotate]; exact he _ _ _ a b
  · rw [← rotate]; exact he _ _ _ a b

theorem complete_angles (S : Finset ℝ) (hs : S.card ≤ 4)
    (hr : ∀ x ∈ S, x ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ θ : Port → ℝ, Angles θ ∧ ∀ x ∈ S, ∃ i, θ i = x := by
  obtain ⟨U,hu,hU⟩ := (Set.Ioc_infinite (show -Real.pi < Real.pi by linarith [Real.pi_pos])).exists_subset_card_eq 4
  obtain ⟨R,hR,hr',he⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := S) (s₂ := U))
    hs (hU ▸ card_le_card subset_union_right)
  refine ⟨R.orderEmbOfFin he,⟨(R.orderEmbOfFin he).strictMono,fun i => ?_⟩,fun x hx => ?_⟩
  · rcases mem_union.mp (hr' (R.orderEmbOfFin_mem he i)) with h|h
    · exact hr _ h
    · exact hu h
  · change x ∈ Set.range (R.orderEmbOfFin he)
    rw [range_orderEmbOfFin]
    exact hR hx

variable {V : Type} [Fintype V] {G : SimpleGraph V} {f : V → Pt}

theorem choose_angles (h : IsStraightLineEmbedding G f) (hd : DegLE G 4) :
    ∃ (θ : V → Port → ℝ) (t : Slots V), Assigned G t ∧ (∀ x, Angles (θ x)) ∧
    ∀ x y, G.Adj x y → θ x (t x y) = vecAngle (f y - f x) := by
  classical
  let A (x y : V) := vecAngle (f y - f x)
  have choose_at (x : V) : ∃ θ : Port → ℝ, Angles θ ∧
      ∀ y, ∃ i, G.Adj x y → θ i = A x y := by
    let S := (Girth.nbr G x).image (A x)
    have hs : S.card ≤ 4 := card_image_le.trans ((Girth.card_nbr G x).trans_le (hd x))
    have hr : ∀ z ∈ S, z ∈ Set.Ioc (-Real.pi) Real.pi := by
      intro z hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hz
      exact vecAngle_range _
    obtain ⟨θ,hθ,he⟩ := complete_angles S hs hr
    refine ⟨θ,hθ,fun y => ?_⟩
    by_cases e : G.Adj x y
    · obtain ⟨i,hi⟩ := he _ (mem_image_of_mem _ (Girth.mem_nbr.mpr e))
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun a => (e a).elim⟩
  choose θ hθ hp using choose_at
  choose t ht using hp
  refine ⟨θ,t,?_,hθ,ht⟩
  intro v u w e a he
  exact congrArg Subtype.val (neighbor_vecAngle_injective h v (a₁ := ⟨u,e⟩) (a₂ := ⟨w,a⟩)
    ((ht v u e).symm.trans ((congrArg (θ v) he).trans (ht v w a))))

end FracDenom.Theta
