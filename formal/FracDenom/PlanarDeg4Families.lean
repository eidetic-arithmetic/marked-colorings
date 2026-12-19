/-
Planar strips with marked endpoints. Each conclusion includes the
treewidth, degree, and planarity bound on the graph after the edge
is added. The integral witness and the constraint on every optimum
hold before adding that edge.
-/
import FracDenom.SpreadWidth
import FracDenom.PlanarExpEmbed
import FracDenom.PlanarExactDyadicEmbed

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace FracDenom

open PlanarEmbed

namespace PlanarDeg4Families

open PlanarDeg4 PlanarDeg4Embed PlanarExpTiles PlanarExpEmbed PlanarExactDyadicTiles PlanarExactDyadicEmbed

/-! ### Part 1: Degree-4 planar exponential denominator family (`Proposition~\ref{planar-exp}`) -/

private def tileNbrs (t : TileKind) (v : Fin (tileCard t)) : List (Fin (tileCard t)) :=
  (tileEdges t).filterMap fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

private def tileHasTriNoVeto (t : TileKind) (v : Fin (tileCard t)) : Bool :=
  let ns := tileNbrs t v
  ns.any fun a => ns.any fun b =>
    tileAdjBool t v a && tileAdjBool t a b && tileAdjBool t b v &&
    !isVetoPair t v a && !isVetoPair t a b && !isVetoPair t b v

private lemma tileHasTriNoVeto_true (t : TileKind) (v : Fin (tileCard t)) :
    tileHasTriNoVeto t v = true := by
  cases t <;> revert v <;> decide

private lemma planarExpGraph_tri_covered (k : ℕ) (hk : 1 ≤ k) :
    ∀ x : ExpVert k, ∃ y z : ExpVert k,
      (planarExpGraph k hk).Adj x y ∧ (planarExpGraph k hk).Adj y z ∧ (planarExpGraph k hk).Adj z x := by
  intro ⟨c, v⟩
  have ht := tileHasTriNoVeto_true (expKind k c) v
  unfold tileHasTriNoVeto at ht
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨a, _, b, _, ⟨⟨⟨⟨⟨hva, hab⟩, hbv⟩, hnv1⟩, hnv2⟩, hnv3⟩⟩ := ht
  have hadj_tile : ∀ u w : Fin (tileCard (expKind k c)),
      tileAdjBool (expKind k c) u w = true → isVetoPair (expKind k c) u w = false →
      (planarExpGraph k hk).Adj ⟨c, u⟩ ⟨c, w⟩ := by
    intro u w huw hnv
    have htw : (tileGraph (expKind k c)).Adj u w := (tileAdjBool_iff _ _ _).1 huw
    have hne : (⟨c, u⟩ : ExpVert k) ≠ ⟨c, w⟩ := fun h =>
      (tileGraph (expKind k c)).ne_of_adj htw (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    refine ⟨⟨hne, Or.inl ⟨rfl, htw⟩⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hc : c = expVetoCell k hk := (Sigma.mk.inj_iff.1 h1).1
      have hu : HEq u (expVetoU k hk).2 := (Sigma.mk.inj_iff.1 h1).2
      have hw : HEq w (expVetoV k hk).2 := (Sigma.mk.inj_iff.1 h2).2
      have hveto : isVetoPair (expKind k c) u w = true := by
        subst hc
        have hgen : ∀ (t : TileKind) (he : t = .topU0Veto) (u' w' : Fin (tileCard t)),
            HEq u' (he.symm ▸ topU0Veto_vetoU : Fin (tileCard t)) →
            HEq w' (he.symm ▸ topU0Veto_vetoV : Fin (tileCard t)) →
            isVetoPair t u' w' = true := by
          intro t he u' w' hu' hw'; subst he
          rw [eq_of_heq hu', eq_of_heq hw']; decide
        exact hgen _ (expKind_vetoCell k hk) u w hu hw
      rw [hveto] at hnv; cases hnv
    · have hc : c = expVetoCell k hk := (Sigma.mk.inj_iff.1 h1).1
      have hu : HEq u (expVetoV k hk).2 := (Sigma.mk.inj_iff.1 h1).2
      have hw : HEq w (expVetoU k hk).2 := (Sigma.mk.inj_iff.1 h2).2
      have hveto : isVetoPair (expKind k c) u w = true := by
        subst hc
        have hgen : ∀ (t : TileKind) (he : t = .topU0Veto) (u' w' : Fin (tileCard t)),
            HEq u' (he.symm ▸ topU0Veto_vetoV : Fin (tileCard t)) →
            HEq w' (he.symm ▸ topU0Veto_vetoU : Fin (tileCard t)) →
            isVetoPair t u' w' = true := by
          intro t he u' w' hu' hw'; subst he
          rw [eq_of_heq hu', eq_of_heq hw']; decide
        exact hgen _ (expKind_vetoCell k hk) u w hu hw
      rw [hveto] at hnv; cases hnv
  exact ⟨⟨c, a⟩, ⟨c, b⟩, hadj_tile v a hva hnv1, hadj_tile a b hab hnv2, hadj_tile b v hbv hnv3⟩

private lemma tileCard_le_33 (t : TileKind) : tileCard t ≤ 33 := by cases t <;> decide

private lemma planarExpGraphPlus_degree_le (k : ℕ) [DecidableRel (planarExpGraphPlus k).Adj]
    (x : ExpVert k) : (planarExpGraphPlus k).degree x ≤ 132 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nbrCells : Finset (ExpCell k) :=
    (Finset.univ : Finset (ExpCell k)).filter fun c =>
      c = x.1 ∨ c = (x.1.1, !x.1.2) ∨
      (c.2 = x.1.2 ∧ (c.1.val = x.1.1.val + 1 ∨ x.1.1.val = c.1.val + 1))
  have hsub : (planarExpGraphPlus k).neighborFinset x ⊆
      nbrCells.sigma (fun c => (Finset.univ : Finset (Fin (tileCard (expKind k c))))) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rcases hy.2 with ⟨hcell, _⟩ | hb | hb | vb | vb
    · exact Or.inl hcell.symm
    · exact Or.inr (Or.inr ⟨hb.1.symm, Or.inl hb.2.1⟩)
    · exact Or.inr (Or.inr ⟨hb.1, Or.inr hb.2.1⟩)
    · right; left; exact Prod.ext vb.1.symm (by rw [vb.2.1, vb.2.2.1]; rfl)
    · right; left; exact Prod.ext vb.1 (by rw [vb.2.1, vb.2.2.1]; rfl)
  have hcells_card : nbrCells.card ≤ 4 := by
    let c0 : ExpCell k := x.1
    let c1 : ExpCell k := (x.1.1, !x.1.2)
    let c2 : ExpCell k := if h : x.1.1.val + 1 < 5 * k + 2 then (⟨x.1.1.val + 1, h⟩, x.1.2) else x.1
    let c3 : ExpCell k := if h : 0 < x.1.1.val then (⟨x.1.1.val - 1, by omega⟩, x.1.2) else x.1
    have hsub4 : nbrCells ⊆ ({c0, c1, c2, c3} : Finset (ExpCell k)) := by
      intro c hc
      rcases (Finset.mem_filter.1 hc).2 with rfl | rfl | ⟨htop, hcol | hcol⟩
      · simp [c0]
      · simp [c1]
      · have hlt : x.1.1.val + 1 < 5 * k + 2 := hcol ▸ c.1.isLt
        have hceq : c = c2 := by
          dsimp only [c2]; rw [dite_eq_left hlt]; exact Prod.ext (Fin.ext hcol) htop
        simp [hceq]
      · have hpos : 0 < x.1.1.val := by omega
        have hceq : c = c3 := by
          dsimp only [c3]; rw [dite_eq_left hpos]; exact Prod.ext (Fin.ext (by dsimp; omega)) htop
        simp [hceq]
    calc nbrCells.card ≤ ({c0, c1, c2, c3} : Finset (ExpCell k)).card := Finset.card_le_card hsub4
      _ ≤ 4 := by
          calc ({c0, c1, c2, c3} : Finset (ExpCell k)).card ≤ ({c1, c2, c3} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c2, c3} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le c1 {c2, c3}]
            _ ≤ ({c3} : Finset _).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le c2 {c3}]
            _ = 4 := by simp
  calc ((planarExpGraphPlus k).neighborFinset x).card
      ≤ (nbrCells.sigma fun c => (Finset.univ : Finset (Fin (tileCard (expKind k c))))).card :=
        Finset.card_le_card hsub
    _ = ∑ c ∈ nbrCells, tileCard (expKind k c) := by simp [Finset.card_sigma]
    _ ≤ ∑ _c ∈ nbrCells, 33 := Finset.sum_le_sum fun c _ => tileCard_le_33 _
    _ = nbrCells.card * 33 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 33 := Nat.mul_le_mul_right 33 hcells_card
    _ = 132 := by norm_num

/-- Read two neighboring columns at a time, including the marked edge. -/
theorem planarExpGraphPlus_width (k : ℕ) :
    TreewidthLE (planarExpGraphPlus k) 131 := by
  apply two_rows (n := 5*k+2) (m := 33) (by omega)
    (fun c => tileCard (expKind k c)) (fun _ => tileCard_le_33 _)
  intro x y h
  rcases h.2 with ⟨e,_⟩|a|a|a|a
  · rw [e]; exact Nat.le_succ _
  · have := a.2.1; omega
  · have := a.2.1; omega
  · rw [a.1]; exact Nat.le_succ _
  · rw [a.1]; exact Nat.le_succ _

/-- A one-sided dyadic threshold using the short strip. -/
theorem planarExpGraph_deg4_veto_denom (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (H : SimpleGraph V') (a' b' : V'),
      a' ≠ b' ∧ ¬ H.Adj a' b' ∧ IsPlanar (H ⊔ edge a' b') ∧
      TreewidthLE (H ⊔ edge a' b') 120251 ∧
      (∀ [DecidableRel (H ⊔ edge a' b').Adj] (x : V'), (H ⊔ edge a' b').degree x ≤ 4) ∧
      Fintype.card V' ≤ 323750 * (k + 1) ∧
      fracChromaticNumber H = 3 ∧
      (∃ l : IntColoring H 3 (2 ^ k), intEvent l.w {a'} {b'} = 1) ∧
      (∀ f : FracColoring H, f.weight = 3 → (1 : ℝ) / 2 ^ k ≤ eventMass f.w {a'} {b'}) ∧
      3 < fracChromaticNumber (H ⊔ edge a' b') ∧
      fracChromaticNumber (H ⊔ edge a' b') ≤ 3 + (1 : ℝ) / 2 ^ k ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q →
        fracChromaticNumber (H ⊔ edge a' b') = p / q →
        (2 ^ k : ℝ) ≤ q := by
  classical
  have hab : expVetoU k hk ≠ expVetoV k hk := by
    intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have hgen : ∀ (t : TileKind) (he : t = .topU0Veto),
        (he.symm ▸ topU0Veto_vetoU : Fin (tileCard t)) ≠ (he.symm ▸ topU0Veto_vetoV) := fun t he => by subst he; decide
    exact hgen _ (expKind_vetoCell k hk) h2
  have hnadj : ¬ (planarExpGraph k hk).Adj (expVetoU k hk) (expVetoV k hk) := fun h =>
    h.2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨V', instF, instD, H, a', b', hab', hnadj', hchiH_ge, hplan', hdeg4, hcard', ⟨Φ, hΦa, hΦb⟩, hsound', hwidth⟩ :=
    spreadAll_isPlanar_deg4 (planarExpGraph k hk) (expVetoU k hk) (expVetoV k hk)
      hab hnadj (planarExpGraphPlus_isPlanar k hk) (planarExpGraph_tri_covered k hk)
  have hw : TreewidthLE (H ⊔ edge a' b') 120251 := by
    apply TreewidthLE.spread.mpr
    refine hwidth 132 131 (by decide) (fun w => ?_) (TreewidthLE.spread.mp ?_)
    · rw [← ncard_neighborSet,planarExpGraph_sup_veto k hk,ncard_neighborSet]
      exact planarExpGraphPlus_degree_le k w
    · rw [planarExpGraph_sup_veto k hk]
      exact planarExpGraphPlus_width k
  have hcard_lin : Fintype.card V' ≤ 323750 * (k + 1) := by
    have hsum : ∑ w : ExpVert k, (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)).degree w ≤
        Fintype.card (ExpVert k) * 132 := by
      have hsup := planarExpGraph_sup_veto k hk
      calc _ ≤ ∑ _w : ExpVert k, 132 := Finset.sum_le_sum fun w _ => by
              have hEq : (planarExpGraph k hk ⊔ edge (expVetoU k hk) (expVetoV k hk)).degree w =
                  (planarExpGraphPlus k).degree w := by
                simp only [SimpleGraph.degree]; congr 1; ext u
                simp only [SimpleGraph.mem_neighborFinset]; rw [hsup]
              rw [hEq]; exact planarExpGraphPlus_degree_le k w
        _ = Fintype.card (ExpVert k) * 132 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hc0 := planarExpGraph_card_le k
    omega
  have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  let fIntH : IntColoring H 3 (2 ^ k) := pullbackInt Φ (planarExpInt k hk)
  have hchiH_le : fracChromaticNumber H ≤ 3 := by
    have := fracChromaticNumber_le (IntColoring.toFrac hs fIntH)
    rwa [IntColoring.toFrac_weight] at this
  have hchiH : fracChromaticNumber H = 3 := le_antisymm hchiH_le hchiH_ge
  have hdisj : Disjoint ({a'} : Finset V') {b'} := Finset.disjoint_singleton.2 hab'
  have hjoin_eq : joinAB H {a'} {b'} = H ⊔ edge a' b' := by
    ext x y
    simp only [joinAB, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, edge, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, Finset.mem_singleton]
    tauto
  have hint : intEvent fIntH.w {a'} {b'} = 1 := by
    dsimp only [fIntH]
    rw [pullbackInt_event,hΦa,hΦb,planarExpInt_event]
  have hmass (f : FracColoring H) (hf : f.weight = 3) :
      (1 : ℝ) / 2 ^ k ≤ eventMass f.w {a'} {b'} := by
    obtain ⟨g,hgw,hgev⟩ := hsound' f hf
    rw [← hgev]
    exact planarExpGraph_compulsory k hk g (hgw.trans (planarExpGraph_chi_eq_three k hk).symm)
  have hgt : 3 < fracChromaticNumber (H ⊔ edge a' b') := by
    rw [← hchiH,← hjoin_eq]
    exact lt_fracChromaticNumber_joinAB hdisj fun f hf =>
      lt_of_lt_of_le (by positivity) (hmass f (hf.trans hchiH))
  have hle : fracChromaticNumber (H ⊔ edge a' b') ≤ 3 + (1 : ℝ) / 2 ^ k := by
    rw [← hjoin_eq]
    let f0 := IntColoring.toFrac hs fIntH
    have h1 := fracChromaticNumber_joinAB_le f0 hdisj
    dsimp only [f0] at h1
    rw [IntColoring.toFrac_weight,IntColoring.toFrac_event,hint] at h1
    simpa using h1
  refine ⟨V', instF, instD, H, a', b', hab', hnadj', hplan', hw, hdeg4, hcard_lin, hchiH,
    ⟨fIntH,hint⟩,hmass,hgt,hle,fun p q hq hpq => ?_⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_gt : (3 * q : ℤ) < p := by
    have : (3 : ℝ) < (p : ℝ) / q := hpq ▸ hgt
    have : (3 : ℝ) * q < p := (lt_div_iff₀ hqpos).1 this
    exact_mod_cast this
  have hp_ge : (3 * q + 1 : ℤ) ≤ p := by omega
  have h1 : ((3 * q + 1 : ℤ) : ℝ) / q ≤ (p : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hp_ge) hqpos.le
  rw [← hpq] at h1
  have h2 : (3 : ℝ) + 1 / q ≤ 3 + 1 / 2 ^ k := by
    have h3 : ((3 * q + 1 : ℤ) : ℝ) / q = 3 + 1 / q := by
      push_cast; field_simp [hqpos.ne']
    linarith
  have h4 : (1 : ℝ) / q ≤ 1 / 2 ^ k := by linarith
  exact (one_div_le_one_div hqpos h2pos).1 h4

/-! ### Part 2: Degree-4 exact dyadic planar forcing family (`Proposition~\ref{planar-exact-dyadic}`) -/

private def isDyadVetoPair : (t : DyadTile) → Fin (dCard t) → Fin (dCard t) → Bool
  | .dyadTopU0, u, v =>
      (u == dyadTopU0_vetoU && v == dyadTopU0_vetoV) ||
      (u == dyadTopU0_vetoV && v == dyadTopU0_vetoU)
  | _, _, _ => false

private def dTileNbrs (t : DyadTile) (v : Fin (dCard t)) : List (Fin (dCard t)) :=
  (dEdges t).filterMap fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none

private def dTileHasTriNoVeto (t : DyadTile) (v : Fin (dCard t)) : Bool :=
  let ns := dTileNbrs t v
  ns.any fun a => ns.any fun b =>
    dAdjBool t v a && dAdjBool t a b && dAdjBool t b v &&
    !isDyadVetoPair t v a && !isDyadVetoPair t a b && !isDyadVetoPair t b v

private lemma dTileHasTriNoVeto_true (t : DyadTile) (v : Fin (dCard t)) :
    dTileHasTriNoVeto t v = true := by
  cases t <;> revert v <;> decide

private lemma planarDyadicGraph_tri_covered (p k : ℕ) :
    ∀ x : DyadVert p k, ∃ y z : DyadVert p k,
      (planarDyadicGraph p k).Adj x y ∧ (planarDyadicGraph p k).Adj y z ∧ (planarDyadicGraph p k).Adj z x := by
  intro ⟨c, v⟩
  have ht := dTileHasTriNoVeto_true (dyadKind p k c) v
  unfold dTileHasTriNoVeto at ht
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨a, _, b, _, ⟨⟨⟨⟨⟨hva, hab⟩, hbv⟩, hnv1⟩, hnv2⟩, hnv3⟩⟩ := ht
  have hadj_tile : ∀ u w : Fin (dCard (dyadKind p k c)),
      dAdjBool (dyadKind p k c) u w = true → isDyadVetoPair (dyadKind p k c) u w = false →
      (planarDyadicGraph p k).Adj ⟨c, u⟩ ⟨c, w⟩ := by
    intro u w huw hnv
    have htw : (dGraph (dyadKind p k c)).Adj u w := (dAdjBool_iff _ _ _).1 huw
    have hne : (⟨c, u⟩ : DyadVert p k) ≠ ⟨c, w⟩ := fun h =>
      (dGraph (dyadKind p k c)).ne_of_adj htw (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    refine ⟨⟨hne, Or.inl ⟨rfl, htw⟩⟩, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hc : c = dyadVetoCell k := (Sigma.mk.inj_iff.1 h1).1
      have hu : HEq u (dyadVetoU p k).2 := (Sigma.mk.inj_iff.1 h1).2
      have hw : HEq w (dyadVetoV p k).2 := (Sigma.mk.inj_iff.1 h2).2
      have hveto : isDyadVetoPair (dyadKind p k c) u w = true := by
        subst hc
        have hgen : ∀ (t : DyadTile) (he : t = .dyadTopU0) (u' w' : Fin (dCard t)),
            HEq u' (he.symm ▸ dyadTopU0_vetoU : Fin (dCard t)) →
            HEq w' (he.symm ▸ dyadTopU0_vetoV : Fin (dCard t)) →
            isDyadVetoPair t u' w' = true := by
          intro t he u' w' hu' hw'; subst he
          rw [eq_of_heq hu', eq_of_heq hw']; decide
        exact hgen _ (dyadKind_vetoCell p k) u w hu hw
      rw [hveto] at hnv; cases hnv
    · have hc : c = dyadVetoCell k := (Sigma.mk.inj_iff.1 h1).1
      have hu : HEq u (dyadVetoV p k).2 := (Sigma.mk.inj_iff.1 h1).2
      have hw : HEq w (dyadVetoU p k).2 := (Sigma.mk.inj_iff.1 h2).2
      have hveto : isDyadVetoPair (dyadKind p k c) u w = true := by
        subst hc
        have hgen : ∀ (t : DyadTile) (he : t = .dyadTopU0) (u' w' : Fin (dCard t)),
            HEq u' (he.symm ▸ dyadTopU0_vetoV : Fin (dCard t)) →
            HEq w' (he.symm ▸ dyadTopU0_vetoU : Fin (dCard t)) →
            isDyadVetoPair t u' w' = true := by
          intro t he u' w' hu' hw'; subst he
          rw [eq_of_heq hu', eq_of_heq hw']; decide
        exact hgen _ (dyadKind_vetoCell p k) u w hu hw
      rw [hveto] at hnv; cases hnv
  exact ⟨⟨c, a⟩, ⟨c, b⟩, hadj_tile v a hva hnv1, hadj_tile a b hab hnv2, hadj_tile b v hbv hnv3⟩

private lemma planarDyadicGraphPlus_degree_le (p k : ℕ) [DecidableRel (planarDyadicGraphPlus p k).Adj]
    (x : DyadVert p k) : (planarDyadicGraphPlus p k).degree x ≤ 168 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let nbrCells : Finset (DyadCell k) :=
    (Finset.univ : Finset (DyadCell k)).filter fun c =>
      c = x.1 ∨ c = (x.1.1, !x.1.2) ∨
      (c.2 = x.1.2 ∧ (c.1.val = x.1.1.val + 1 ∨ x.1.1.val = c.1.val + 1))
  have hsub : (planarDyadicGraphPlus p k).neighborFinset x ⊆
      nbrCells.sigma (fun c => (Finset.univ : Finset (Fin (dCard (dyadKind p k c))))) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rcases hy.2 with ⟨hcell, _⟩ | hb | hb | vb | vb
    · exact Or.inl hcell.symm
    · exact Or.inr (Or.inr ⟨hb.1.symm, Or.inl hb.2.1.symm⟩)
    · exact Or.inr (Or.inr ⟨hb.1, Or.inr hb.2.1.symm⟩)
    · right; left; exact Prod.ext vb.1.symm (by rw [vb.2.1, vb.2.2.1]; rfl)
    · right; left; exact Prod.ext vb.1 (by rw [vb.2.1, vb.2.2.1]; rfl)
  have hcells_card : nbrCells.card ≤ 4 := by
    let c0 : DyadCell k := x.1
    let c1 : DyadCell k := (x.1.1, !x.1.2)
    let c2 : DyadCell k := if h : x.1.1.val + 1 < 12 * k + 4 then (⟨x.1.1.val + 1, h⟩, x.1.2) else x.1
    let c3 : DyadCell k := if h : 0 < x.1.1.val then (⟨x.1.1.val - 1, by omega⟩, x.1.2) else x.1
    have hsub4 : nbrCells ⊆ ({c0, c1, c2, c3} : Finset (DyadCell k)) := by
      intro c hc
      rcases (Finset.mem_filter.1 hc).2 with rfl | rfl | ⟨htop, hcol | hcol⟩
      · simp [c0]
      · simp [c1]
      · have hlt : x.1.1.val + 1 < 12 * k + 4 := hcol ▸ c.1.isLt
        have hceq : c = c2 := by
          dsimp only [c2]; rw [dite_eq_left hlt]; exact Prod.ext (Fin.ext hcol) htop
        simp [hceq]
      · have hpos : 0 < x.1.1.val := by omega
        have hceq : c = c3 := by
          dsimp only [c3]; rw [dite_eq_left hpos]; exact Prod.ext (Fin.ext (by dsimp; omega)) htop
        simp [hceq]
    calc nbrCells.card ≤ ({c0, c1, c2, c3} : Finset (DyadCell k)).card := Finset.card_le_card hsub4
      _ ≤ 4 := by
          calc ({c0, c1, c2, c3} : Finset (DyadCell k)).card ≤ ({c1, c2, c3} : Finset _).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({c2, c3} : Finset _).card + 1 + 1 := by linarith [Finset.card_insert_le c1 {c2, c3}]
            _ ≤ ({c3} : Finset _).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le c2 {c3}]
            _ = 4 := by simp
  calc ((planarDyadicGraphPlus p k).neighborFinset x).card
      ≤ (nbrCells.sigma fun c => (Finset.univ : Finset (Fin (dCard (dyadKind p k c))))).card :=
        Finset.card_le_card hsub
    _ = ∑ c ∈ nbrCells, dCard (dyadKind p k c) := by simp [Finset.card_sigma]
    _ ≤ ∑ _c ∈ nbrCells, 42 := Finset.sum_le_sum fun c _ => dCard_le _
    _ = nbrCells.card * 42 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 42 := Nat.mul_le_mul_right 42 hcells_card
    _ = 168 := by norm_num

/-- Read two neighboring columns at a time, including the marked edge. -/
theorem planarDyadicGraphPlus_width (p k : ℕ) :
    TreewidthLE (planarDyadicGraphPlus p k) 167 := by
  apply two_rows (n := 12*k+4) (m := 42) (by omega)
    (fun c => dCard (dyadKind p k c)) (fun _ => dCard_le _)
  intro x y h
  rcases h.2 with ⟨e,_⟩|a|a|a|a
  · rw [e]; exact Nat.le_succ _
  · have := a.2.1; omega
  · have := a.2.1; omega
  · rw [a.1]; exact Nat.le_succ _
  · rw [a.1]; exact Nat.le_succ _

/-- Exact dyadic overlap using the two-sided strip. -/
theorem planarDyadicGraph_deg4_exact_forcing (p k : ℕ) (hk : 1 ≤ k) (hp_odd : p % 2 = 1) (hp_lt : p < 2 ^ k) :
    ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V')
      (H : SimpleGraph V') (a' b' : V'),
      a' ≠ b' ∧ ¬ H.Adj a' b' ∧ IsPlanar (H ⊔ edge a' b') ∧
      TreewidthLE (H ⊔ edge a' b') 195383 ∧
      (∀ [DecidableRel (H ⊔ edge a' b').Adj] (x : V'), (H ⊔ edge a' b').degree x ≤ 4) ∧
      Fintype.card V' ≤ 1235850 * (k + 1) ∧
      fracChromaticNumber H = 3 ∧
      (∃ fInt : IntColoring H 3 (2 ^ k), intEvent fInt.w {a'} {b'} = p) ∧
      ∀ f : FracColoring H, f.weight = 3 →
        eventMass f.w {a'} {b'} = (p : ℝ) / (2 : ℝ) ^ k := by
  let : DecidableRel (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)).Adj :=
    Classical.decRel _
  let : DecidableRel (planarDyadicGraphPlus p k).Adj := Classical.decRel _
  have hab : dyadVetoU p k ≠ dyadVetoV p k := by
    intro h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    have hgen : ∀ (t : DyadTile) (he : t = .dyadTopU0),
        (he.symm ▸ dyadTopU0_vetoU : Fin (dCard t)) ≠ (he.symm ▸ dyadTopU0_vetoV) := fun t he => by subst he; decide
    exact hgen _ (dyadKind_vetoCell p k) h2
  have hnadj : ¬ (planarDyadicGraph p k).Adj (dyadVetoU p k) (dyadVetoV p k) := fun h =>
    h.2 (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨V', instF, instD, H, a', b', hab', hnadj', hchiH_ge, hplan', hdeg4, hcard', ⟨Φ, hΦa, hΦb⟩, hsound', hwidth⟩ :=
    spreadAll_isPlanar_deg4 (planarDyadicGraph p k) (dyadVetoU p k) (dyadVetoV p k)
      hab hnadj (planarDyadicGraphPlus_isPlanar p k) (planarDyadicGraph_tri_covered p k)
  have hw : TreewidthLE (H ⊔ edge a' b') 195383 := by
    apply TreewidthLE.spread.mpr
    refine hwidth 168 167 (by decide) (fun w => ?_) (TreewidthLE.spread.mp ?_)
    · rw [← ncard_neighborSet,planarDyadicGraph_sup_veto p k,ncard_neighborSet]
      exact planarDyadicGraphPlus_degree_le p k w
    · rw [planarDyadicGraph_sup_veto p k]
      exact planarDyadicGraphPlus_width p k
  have hcard_lin : Fintype.card V' ≤ 1235850 * (k + 1) := by
    have hsum : ∑ w : DyadVert p k, (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)).degree w ≤
        Fintype.card (DyadVert p k) * 168 := by
      have hsup := planarDyadicGraph_sup_veto p k
      calc _ ≤ ∑ _w : DyadVert p k, 168 := Finset.sum_le_sum fun w _ => by
              have hEq : (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)).degree w =
                  (planarDyadicGraphPlus p k).degree w := by
                have h1 : ∀ u, (planarDyadicGraph p k ⊔ edge (dyadVetoU p k) (dyadVetoV p k)).Adj w u ↔
                    (planarDyadicGraphPlus p k).Adj w u := fun u => by rw [hsup]
                simpa only [SimpleGraph.degree] using congrArg Finset.card (Finset.ext fun u => by
                  simp only [SimpleGraph.mem_neighborFinset]; exact h1 u)
              rw [hEq]; exact planarDyadicGraphPlus_degree_le p k w
        _ = Fintype.card (DyadVert p k) * 168 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hc0 := planarDyadicGraph_card_le p k
    omega
  have hs : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  let fIntH : IntColoring H 3 (2 ^ k) := pullbackInt Φ (planarDyadicInt p k hk hp_odd hp_lt)
  have hfIntH_ev : intEvent fIntH.w {a'} {b'} = p := by
    dsimp only [fIntH]
    rw [pullbackInt_event, hΦa, hΦb]
    exact planarDyadicInt_event p k hk hp_odd hp_lt
  have hchiH_le : fracChromaticNumber H ≤ 3 := by
    have := fracChromaticNumber_le (IntColoring.toFrac hs fIntH)
    rwa [IntColoring.toFrac_weight] at this
  have hchiH : fracChromaticNumber H = 3 := le_antisymm hchiH_le hchiH_ge
  exact ⟨V', instF, instD, H, a', b', hab', hnadj', hplan', hw, hdeg4, hcard_lin, hchiH, ⟨fIntH, hfIntH_ev⟩, fun f hf => by
    obtain ⟨g, hgw, hgev⟩ := hsound' f hf
    rw [← hgev]
    exact planarDyadicGraph_exact_sound p k hk hp_odd hp_lt g hgw⟩

end PlanarDeg4Families

end FracDenom
