/-
Local-anchor three-sector compiler over ANY connected planar macro-graph `M`, plus the
general-position ear-augmented `SimpleDrawing` theorem (`localGraph_generalDrawing_with_ears`)
that turns ANY `M`-local triangle-covered micro-graph `G` (with an intra-node veto pair `(a, b)`)
into an ear-augmented graph `earGraph G` with:
1. A `GeneralDrawing (earGraph G ⊔ edge (.inl a) (.inl b))` having `O(|V_M|)` crossings;
2. The veto edge `(.inl a, .inl b)` guaranteed 100% UNCROSSED;
3. Every vertex of `earGraph G` lying in a 100% UNCROSSED private ear triangle!
4. Exact soundness (restriction to `G`) and real + scale-`s` integral completeness (via
   homomorphism `earProj : earGraph G →g G`).
-/
import FracDenom.Sectors
import FracDenom.PlanarCrossoverEmbed

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace FracDenom

open PlanarEmbed PlanarCrossover PlanarDeg4 PlanarDeg4Embed
  PlanarCrossoverGeom PlanarCrossoverEmbed

namespace LocalSectors

/-! ### Part 1: Local-anchor three-sector graph over a connected macro-graph `M` -/

/-- A three-sector system `Y : Sectors.Sys W C E` hosted locally on a macro-graph `M`:
each wire, clause, and equality has a host macro-node, and every clause/equality interacts ONLY
within the same macro-node or across edges of `M`! -/
structure HostedSys {VM : Type} (M : SimpleGraph VM) (W C E : Type) where
  sys : Sectors.Sys W C E
  hostW : W → VM
  hostC : C → VM
  hostE : E → VM
  clause_local : ∀ (c : C) (j : Fin 3),
    hostC c = hostW (sys.lit c j).1 ∨ M.Adj (hostC c) (hostW (sys.lit c j).1)
  clause_pair_local : ∀ (c : C) (i j : Fin 3),
    hostW (sys.lit c i).1 = hostW (sys.lit c j).1 ∨
    M.Adj (hostW (sys.lit c i).1) (hostW (sys.lit c j).1)
  eqn_local1 : ∀ e : E,
    hostE e = hostW (sys.eqn e).1 ∨ M.Adj (hostE e) (hostW (sys.eqn e).1)
  eqn_local2 : ∀ e : E,
    hostE e = hostW (sys.eqn e).2 ∨ M.Adj (hostE e) (hostW (sys.eqn e).2)

section LocalGraph

variable {VM W C E : Type} [Fintype VM] [DecidableEq VM]
  [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  {M : SimpleGraph VM} (H : HostedSys M W C E)

/-- Host macro-node of each wire `x : Sectors.Wire W E = W ⊕ E`. -/
def hostWire : Sectors.Wire W E → VM
  | Sum.inl w => H.hostW w
  | Sum.inr e => H.hostE e

/-- Tables of the local-anchor compiler: one anchor per macro-node `VM`, two rows per wire,
one selector per clause. -/
abbrev LocalTab (VM W C E : Type) := VM ⊕ (Sectors.Wire W E × Bool) ⊕ C

abbrev lAnchor (v : VM) : LocalTab VM W C E := Sum.inl v
abbrev lRow (x : Sectors.Wire W E) (a : Bool) : LocalTab VM W C E := Sum.inr (Sum.inl (x, a))
abbrev lSel (c : C) : LocalTab VM W C E := Sum.inr (Sum.inr c)

/-- Host macro-node of every vertex `(tab, r) : LocalTab VM W C E × Fin 3`. -/
def localHost : LocalTab VM W C E × Fin 3 → VM
  | (Sum.inl v, _) => v
  | (Sum.inr (Sum.inl (x, _)), _) => hostWire H x
  | (Sum.inr (Sum.inr c), _) => H.hostC c

/-- Directed conflict relation for the local-anchor three-sector graph. -/
def LocalForbid (t : Fin 3) (l m : Sectors.Wire W E × Bool)
    (u v : LocalTab VM W C E × Fin 3) : Prop :=
  u = (lRow l.1 l.2, t) ∧ v = (lRow m.1 (!m.2), t + 1)

def LocalConf (u v : LocalTab VM W C E × Fin 3) : Prop :=
  -- Anchor synchronization (`prop_edge`) along every edge of `M`
  (∃ a b : VM, M.Adj a b ∧
    ((u = (lAnchor b, 2) ∧ v = (lAnchor a, 0)) ∨
     (u = (lAnchor b, 2) ∧ v = (lAnchor a, 1)) ∨
     (u = (lAnchor b, 0) ∧ v = (lAnchor a, 1)))) ∨
  -- Local prism edges `(anchor (hostWire x), r)` -- `(row x a, r + 2)`
  (∃ x a r, u = (lAnchor (hostWire H x), r) ∧ v = (lRow x a, r + 2)) ∨
  -- Row complementarity `(row x false, r)` -- `(row x true, r)`
  (∃ x r, u = (lRow x false, r) ∧ v = (lRow x true, r)) ∨
  -- Sector-0 clauses
  (∃ c i j, i ≠ j ∧ LocalForbid 0 (Sectors.up (H.sys.lit c i)) (Sectors.up (H.sys.lit c j)) u v) ∨
  (∃ c j, u = (lSel c, j) ∧ v = (lRow (Sum.inl (H.sys.lit c j).1) (!(H.sys.lit c j).2), 0)) ∨
  -- Sector-1 & sector-2 equality bridges
  (∃ e a, LocalForbid 1 (Sum.inl (H.sys.eqn e).1, a) (Sum.inr e, !a) u v) ∨
  (∃ e a, LocalForbid 2 (Sum.inr e, a) (Sum.inl (H.sys.eqn e).2, !a) u v)

/-- The local-anchor three-sector graph on `LocalTab VM W C E × Fin 3`. -/
def localGraph : SimpleGraph (LocalTab VM W C E × Fin 3) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ LocalConf H u v ∨ LocalConf H v u
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h => by
    have hconf : ¬ LocalConf H u u := by
      rintro (⟨a, b, hab, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
              ⟨x, a, r, h1, h2⟩ | ⟨x, r, h1, h2⟩ | ⟨c, i, j, _, h1, h2⟩ |
              ⟨c, j, h1, h2⟩ | ⟨e, a, h1, h2⟩ | ⟨e, a, h1, h2⟩)
      · rw [h1] at h2; injection h2 with _ hne; exact absurd hne (by decide)
      · rw [h1] at h2; injection h2 with _ hne; exact absurd hne (by decide)
      · rw [h1] at h2; injection h2 with _ hne; exact absurd hne (by decide)
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; injection h2 with _ h01; exact absurd h01 (by decide)
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; injection h2 with _ h12; exact absurd h12 (by decide)
      · rw [h1] at h2; injection h2 with _ h20; exact absurd h20 (by decide)
    rcases h with ⟨_, hne⟩ | h | h
    · exact hne rfl
    · exact hconf h
    · exact hconf h⟩

/-- Every edge of `localGraph H` is `M`-local (either intra-node or across an edge of `M`)! -/
lemma localGraph_isLocal {u v : LocalTab VM W C E × Fin 3} (hadj : (localGraph H).Adj u v) :
    localHost H u = localHost H v ∨ M.Adj (localHost H u) (localHost H v) := by
  have hconf : ∀ a b, LocalConf H a b → localHost H a = localHost H b ∨ M.Adj (localHost H a) (localHost H b) := by
    rintro a b (⟨x, y, hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                ⟨x, f, r, rfl, rfl⟩ | ⟨x, r, rfl, rfl⟩ | ⟨c, i, j, _, rfl, rfl⟩ |
                ⟨c, j, rfl, rfl⟩ | ⟨e, f, rfl, rfl⟩ | ⟨e, f, rfl, rfl⟩)
    · exact Or.inr (M.symm.symm _ _ hxy)
    · exact Or.inr (M.symm.symm _ _ hxy)
    · exact Or.inr (M.symm.symm _ _ hxy)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact H.clause_pair_local c i j
    · exact H.clause_local c j
    · rcases H.eqn_local1 e with h | h
      · exact Or.inl h.symm
      · exact Or.inr (M.symm.symm _ _ h)
    · exact H.eqn_local2 e
  rcases hadj with ⟨h1, _⟩ | h | h
  · rcases u with ⟨tu, ru⟩; rcases v with ⟨tv, rv⟩; dsimp only at h1; subst h1; left
    rcases tu with v | ⟨x, a⟩ | c <;> rfl
  · exact hconf u v h
  · rcases hconf v u h with heq | hadjM
    · exact Or.inl heq.symm
    · exact Or.inr (M.symm.symm _ _ hadjM)

/-- Every vertex `(tab, r)` of `localGraph H` lies in its own 3-vertex table triangle! -/
lemma localGraph_tri_covered (u : LocalTab VM W C E × Fin 3) :
    ∃ x y : LocalTab VM W C E × Fin 3,
      (localGraph H).Adj u x ∧ (localGraph H).Adj x y ∧ (localGraph H).Adj y u := by
  rcases u with ⟨tu, ru⟩
  fin_cases ru
  · exact ⟨(tu, 1), (tu, 2), Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩⟩
  · exact ⟨(tu, 2), (tu, 0), Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩⟩
  · exact ⟨(tu, 0), (tu, 1), Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩, Or.inl ⟨rfl, by dsimp only; decide⟩⟩

/-- Graph homomorphism `localProj : localGraph H →g Sectors.graph H.sys` collapsing all local
anchors `lAnchor v` to the single global `Sectors.anchor`!
Pulling back along `localProj` lifts ALL real and scale-`s` integral colorings in ONE line! -/
noncomputable def localProj : localGraph H →g Sectors.graph H.sys where
  toFun
    | (Sum.inl _, r) => (Sectors.anchor, r)
    | (Sum.inr x, r) => (Sum.inr x, r)
  map_rel' {u v} hadj := by
    have hconf : ∀ a b, LocalConf H a b → (Sectors.graph H.sys).Adj
        (match a with | (Sum.inl _, r) => (Sectors.anchor, r) | (Sum.inr x, r) => (Sum.inr x, r))
        (match b with | (Sum.inl _, r) => (Sectors.anchor, r) | (Sum.inr x, r) => (Sum.inr x, r)) := by
      rintro a b (⟨x, y, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
                  ⟨x, f, r, rfl, rfl⟩ | ⟨x, r, rfl, rfl⟩ | ⟨c, i, j, hij, rfl, rfl⟩ |
                  ⟨c, j, rfl, rfl⟩ | ⟨e, f, rfl, rfl⟩ | ⟨e, f, rfl, rfl⟩)
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide), Or.inl (Or.inl rfl)⟩
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide), Or.inl (Or.inl rfl)⟩
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide), Or.inl (Or.inl rfl)⟩
      · exact ⟨by simp [Sectors.anchor], Or.inl (Or.inr (Or.inl ⟨x, f, r, rfl, rfl⟩))⟩
      · exact ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨x, r, rfl, rfl⟩)))⟩
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, j, hij, rfl, rfl⟩))))⟩
      · exact ⟨by simp,
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, j, rfl, rfl⟩)))))⟩
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f, rfl, rfl⟩))))))⟩
      · exact ⟨by intro h; injection h with _ h2; exact absurd h2 (by decide),
          Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, f, rfl, rfl⟩))))))⟩
    rcases hadj with ⟨h1, h2⟩ | h | h
    · rcases u with ⟨tu, ru⟩; rcases v with ⟨tv, rv⟩; dsimp at h1 h2; subst h1
      cases tu <;> exact ⟨fun h => h2 (congrArg Prod.snd h), Or.inl (Or.inl rfl)⟩
    · exact hconf u v h
    · exact (Sectors.graph H.sys).symm.symm _ _ (hconf v u h)

/-- **Soundness of `localGraph H`** (when `M` is connected): every weight-3 fractional coloring
`f` of `localGraph H` projects to a weight-3 fractional coloring `g` of `Sectors.graph H.sys`
with IDENTICAL event masses `eventMass g markA (markB w) = eventMass f {(lAnchor v₀, 0)} {(lRow (inl w) false, 1)}`! -/
theorem localGraph_sound (hconn : M.Connected) (v₀ : VM)
    (f : FracColoring (localGraph H)) (hf : f.weight = 3) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool),
      H.sys.Meets p σ ∧
      ∀ w : W, (∑ o ∈ Finset.univ.filter (fun o => σ o w = true), p o) =
        eventMass f.w {(lAnchor v₀, 0)} {(lRow (Sum.inl w) false, 1)} := by
  classical
  -- Step 1: On EVERY supported independent set `I`, all local anchors `lAnchor v` agree with `lAnchor v₀`!
  have hsync_adj : ∀ a b : VM, M.Adj a b →
      ∀ I : Finset (LocalTab VM W C E × Fin 3), f.w I ≠ 0 →
      ∀ r : Fin 3, (lAnchor b, r) ∈ I ↔ (lAnchor a, r) ∈ I := by
    intro a b hab
    exact PlanarExactDyadicEmbed.propEdge_sync_graph hf
      (s := fun r => (lAnchor a, r)) (d := fun r => (lAnchor b, r))
      (fun x y hxy => Or.inl ⟨rfl, hxy⟩) (fun x y hxy => Or.inl ⟨rfl, hxy⟩)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
      (Or.inr (Or.inl (Or.inl ⟨a, b, hab, Or.inl ⟨rfl, rfl⟩⟩)))
      (Or.inr (Or.inl (Or.inl ⟨a, b, hab, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
      (Or.inr (Or.inl (Or.inl ⟨a, b, hab, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)))
  have hsync_all : ∀ v : VM, ∀ I : Finset (LocalTab VM W C E × Fin 3), f.w I ≠ 0 →
      ∀ r : Fin 3, (lAnchor v, r) ∈ I ↔ (lAnchor v₀, r) ∈ I := by
    intro v I hI r
    obtain ⟨walk⟩ := hconn v₀ v
    induction walk with
    | nil => exact Iff.rfl
    | @cons x y z hxy _ ih => exact ih.trans (hsync_adj x y hxy I hI r)
  -- Step 2: Project `f` to `g : FracColoring (Sectors.graph H.sys)` by reading `Sectors.anchor` from `lAnchor v₀`!
  let collapse : Finset (LocalTab VM W C E × Fin 3) → Finset (Sectors.Tab W C E × Fin 3) := fun I =>
    Finset.univ.filter fun p => match p with
      | (Sum.inl (), r) => (lAnchor v₀, r) ∈ I
      | (Sum.inr x, r) => (Sum.inr x, r) ∈ I
  let gw : Finset (Sectors.Tab W C E × Fin 3) → ℝ := fun J =>
    ∑ I ∈ Finset.univ.filter (fun I => collapse I = J), f.w I
  have hcol_indep : ∀ I, f.w I ≠ 0 → (Sectors.graph H.sys).IsIndepSet (collapse I : Set _) := by
    intro I hI
    have hIind : (localGraph H).IsIndepSet (I : Set _) := by by_contra hn; exact hI (f.indep I hn)
    have hno : ∀ a b, (localGraph H).Adj a b → ¬ (a ∈ I ∧ b ∈ I) := fun a b hab ⟨ha, hb⟩ =>
      hIind (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) ((localGraph H).ne_of_adj hab) hab
    intro p hp q hq hpq hadj
    simp only [collapse, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    have hconf_no : ∀ a b : Sectors.Tab W C E × Fin 3, Sectors.Conf H.sys a b →
        (match a with | (Sum.inl (), r) => (lAnchor v₀, r) ∈ I | (Sum.inr x, r) => (Sum.inr x, r) ∈ I) →
        (match b with | (Sum.inl (), r) => (lAnchor v₀, r) ∈ I | (Sum.inr x, r) => (Sum.inr x, r) ∈ I) → False := by
      rintro a b (⟨x, f', r, rfl, rfl⟩ | ⟨x, r, rfl, rfl⟩ | ⟨c, i, j, hij, rfl, rfl⟩ |
                  ⟨c, j, rfl, rfl⟩ | ⟨e, f', rfl, rfl⟩ | ⟨e, f', rfl, rfl⟩) ha hb
      · have hanc : (lAnchor (hostWire H x), r) ∈ I := (hsync_all (hostWire H x) I hI r).2 ha
        exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inl ⟨x, f', r, rfl, rfl⟩)))) ⟨hanc, hb⟩
      · exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨x, r, rfl, rfl⟩))))) ⟨ha, hb⟩
      · exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, i, j, hij, rfl, rfl⟩)))))) ⟨ha, hb⟩
      · exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, j, rfl, rfl⟩))))))) ⟨ha, hb⟩
      · exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, f', rfl, rfl⟩)))))))) ⟨ha, hb⟩
      · exact hno _ _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, f', rfl, rfl⟩)))))))) ⟨ha, hb⟩
    rcases hadj with ⟨hne, (h1 | h) | (h1 | h)⟩
    · rcases p with ⟨tp, rp⟩; rcases q with ⟨tq, rq⟩; dsimp at h1; subst h1
      have h2 : rp ≠ rq := fun hr => hne (Prod.ext rfl hr)
      cases tp with
      | inl u => cases u; dsimp only at hp hq; exact hno (lAnchor v₀, rp) (lAnchor v₀, rq) (Or.inl ⟨rfl, h2⟩) ⟨hp, hq⟩
      | inr x => dsimp only at hp hq; exact hno (Sum.inr x, rp) (Sum.inr x, rq) (Or.inl ⟨rfl, h2⟩) ⟨hp, hq⟩
    · exact hconf_no p q h hp hq
    · rcases p with ⟨tp, rp⟩; rcases q with ⟨tq, rq⟩; dsimp at h1; subst h1
      have h2 : rp ≠ rq := fun hr => hne (Prod.ext rfl hr)
      cases tq with
      | inl u => cases u; dsimp only at hp hq; exact hno (lAnchor v₀, rp) (lAnchor v₀, rq) (Or.inl ⟨rfl, h2⟩) ⟨hp, hq⟩
      | inr x => dsimp only at hp hq; exact hno (Sum.inr x, rp) (Sum.inr x, rq) (Or.inl ⟨rfl, h2⟩) ⟨hp, hq⟩
    · exact hconf_no q p h hq hp
  let g : FracColoring (Sectors.graph H.sys) := {
    w := gw
    nonneg := fun J => Finset.sum_nonneg fun I _ => f.nonneg I
    indep := fun J hJ => by
      refine Finset.sum_eq_zero fun I hI => ?_
      have hc : collapse I = J := (Finset.mem_filter.1 hI).2
      by_contra h0; exact hJ (hc ▸ hcol_indep I h0)
    cover := fun p => by
      let target : LocalTab VM W C E × Fin 3 := match p with
        | (Sum.inl (), r) => (lAnchor v₀, r)
        | (Sum.inr x, r) => (Sum.inr x, r)
      have hcov : cov gw p = cov f.w target := by
        unfold cov gw
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext I; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨J, hpJ, rfl⟩; rcases p with ⟨tp | x, r⟩
            · cases tp; exact (Finset.mem_filter.1 hpJ).2
            · exact (Finset.mem_filter.1 hpJ).2
          · intro ht; refine ⟨collapse I, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rcases p with ⟨tp | x, r⟩
            · cases tp; exact ht
            · exact ht
        · intro J1 _ J2 _ hne
          exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
      change 1 ≤ cov gw p; rw [hcov]; exact f.cover target }
  have hgw : g.weight = 3 := by
    unfold FracColoring.weight; dsimp only [g, gw]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := collapse) (f := f.w) (fun _ _ => Finset.mem_univ _)]
    exact hf
  have hgev : ∀ w : W, eventMass g.w Sectors.markA (Sectors.markB w) =
      eventMass f.w {(lAnchor v₀, 0)} {(lRow (Sum.inl w) false, 1)} := by
    intro w; unfold eventMass; dsimp only [g, gw]
    have hA : (Sectors.markA : Finset (Sectors.Tab W C E × Fin 3)) = {(Sectors.anchor, 0)} :=
      Finset.image_singleton _ _
    have hB : (Sectors.markB w : Finset (Sectors.Tab W C E × Fin 3)) = {(Sectors.row (Sum.inl w) false, 1)} :=
      Finset.image_singleton _ _
    have hme : ∀ J : Finset (Sectors.Tab W C E × Fin 3),
        MeetsBoth Sectors.markA (Sectors.markB w) J ↔
          (Sectors.anchor, 0) ∈ J ∧ (Sectors.row (Sum.inl w) false, 1) ∈ J := fun J => by
      rw [hA, hB]; simp [MeetsBoth, Finset.Nonempty, Finset.mem_inter]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hme]
      have hme2 : MeetsBoth {(lAnchor v₀, 0)} {(lRow (Sum.inl w) false, 1)} I ↔
          (lAnchor v₀, 0) ∈ I ∧ (lRow (Sum.inl w) false, 1) ∈ I := by
        simp [MeetsBoth, Finset.Nonempty, Finset.mem_inter]
      rw [hme2]
      constructor
      · rintro ⟨J, ⟨h1, h2⟩, rfl⟩
        exact ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨collapse I, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩⟩, rfl⟩
    · intro J1 _ J2 _ hne
      exact Finset.disjoint_filter.2 fun I _ h1 h2 => hne (h1.symm.trans h2)
  have htr := (Sectors.transfer_real H.sys (fun w => eventMass f.w {(lAnchor v₀, 0)} {(lRow (Sum.inl w) false, 1)})).1
    ⟨g, hgw, hgev⟩
  exact htr

/-- **Exact scale-`s` integral completeness of `localGraph H`**: any `s` trials satisfying `H.sys`
lift directly to `IntColoring (localGraph H) 3 s` via `pullbackInt (localProj H)`! -/
theorem localGraph_lift_int {s : ℕ} (v₀ : VM) (σ : Fin s → W → Bool)
    (hok : ∀ k, H.sys.Ok (σ k))
    (hc : ∀ e, (Finset.univ.filter fun k => σ k (H.sys.eqn e).1 = true).card =
      (Finset.univ.filter fun k => σ k (H.sys.eqn e).2 = true).card) :
    ∃ l : IntColoring (localGraph H) 3 s, ∀ w : W,
      intEvent l.w {(lAnchor v₀, 0)} {(lRow (Sum.inl w) false, 1)} =
        (Finset.univ.filter fun k => σ k w = true).card := by
  obtain ⟨l0, hl0⟩ := Sectors.transfer_int H.sys σ hok hc
  refine ⟨pullbackInt (localProj H) l0, fun w => ?_⟩
  rw [pullbackInt_event]
  have hEq : intEvent l0.w {(localProj H) (lAnchor v₀, 0)} {(localProj H) (lRow (Sum.inl w) false, 1)} =
      intEvent l0.w Sectors.markA (Sectors.markB w) := by
    have hA : (Sectors.markA : Finset (Sectors.Tab W C E × Fin 3)) = {(Sectors.anchor, 0)} :=
      Finset.image_singleton _ _
    have hB : (Sectors.markB w : Finset (Sectors.Tab W C E × Fin 3)) = {(Sectors.row (Sum.inl w) false, 1)} :=
      Finset.image_singleton _ _
    rw [hA, hB]; rfl
  rw [hEq, hl0 w]

end LocalGraph

/-! ### Part 2: Ear-augmented `M`-local `GeneralDrawing` with uncrossed veto edge & uncrossed ears -/

section LocalEarDrawing

variable {VM V : Type} [Fintype VM] [DecidableEq VM] [Fintype V] [DecidableEq V]

/-- Vertices of the private-ear augmentation: `V ⊕ (V × Fin 2)` (`3 * |V|` vertices). -/
abbrev EarVert (V : Type*) := V ⊕ (V × Fin 2)

/-- Attach a private 2-vertex ear triangle `(v, (v, 0), (v, 1))` to every vertex `v : V` of `G`. -/
def earGraph (G : SimpleGraph V) : SimpleGraph (EarVert V) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (v, _) => u = v
    | Sum.inr (v, _), Sum.inl u => u = v
    | Sum.inr (u, i), Sum.inr (v, j) => u = v ∧ i ≠ j
  symm := ⟨fun x y h => by
    cases x with
    | inl u => cases y with | inl v => exact G.symm.symm _ _ h | inr p => exact h
    | inr p => cases y with | inl v => exact h | inr q => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G.loopless.irrefl u h
    | inr p => exact h.2 rfl⟩

/-- Homomorphism `earGraph G →g G` whenever `G` is triangle-covered! -/
noncomputable def earProjHom {G : SimpleGraph V}
    (htri : ∀ v : V, ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) :
    earGraph G →g G where
  toFun
    | Sum.inl v => v
    | Sum.inr (v, k) => if k = 0 then Classical.choose (htri v)
                        else Classical.choose (Classical.choose_spec (htri v))
  map_rel' {x y} hadj := by
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hadj
      | inr p =>
        rcases p with ⟨v, k⟩; dsimp [earGraph] at hadj; subst hadj
        have hsp := Classical.choose_spec (Classical.choose_spec (htri u))
        dsimp only; split_ifs
        · exact hsp.1
        · exact G.symm.symm _ _ hsp.2.2
    | inr p =>
      rcases p with ⟨u, k⟩
      cases y with
      | inl v =>
        dsimp [earGraph] at hadj; subst hadj
        have hsp := Classical.choose_spec (Classical.choose_spec (htri v))
        dsimp only; split_ifs
        · exact G.symm.symm _ _ hsp.1
        · exact hsp.2.2
      | inr q =>
        rcases q with ⟨v, l⟩; dsimp [earGraph] at hadj
        rcases hadj with ⟨rfl, hkl⟩
        have hsp := Classical.choose_spec (Classical.choose_spec (htri u))
        rcases k with ⟨kv, hkv⟩; rcases l with ⟨lv, hlv⟩
        interval_cases kv <;> interval_cases lv
        · exact absurd rfl hkl
        · exact hsp.2.1
        · exact G.symm.symm _ _ hsp.2.1
        · exact absurd rfl hkl

/-- Soundness of `earGraph G`: restricting any weight-3 coloring to `Sum.inl` yields a weight-3
coloring of `G` with identical `{a, b}` event mass! -/
lemma earGraph_sound {G : SimpleGraph V} (f : FracColoring (earGraph G)) (hf : f.weight = 3) :
    ∃ g : FracColoring G, g.weight = 3 ∧
      ∀ a b : V, eventMass g.w {a} {b} = eventMass f.w {.inl a} {.inl b} := by
  classical
  let res : Finset (EarVert V) → Finset V := fun J => Finset.univ.filter fun v => Sum.inl v ∈ J
  let gw : Finset V → ℝ := fun I => ∑ J ∈ Finset.univ.filter (fun J => res J = I), f.w J
  let g : FracColoring G := {
    w := gw
    nonneg := fun I => Finset.sum_nonneg fun J _ => f.nonneg J
    indep := fun I hI => by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hresJ : res J = I := (Finset.mem_filter.1 hJ).2
      by_contra h0
      have hJind : (earGraph G).IsIndepSet (J : Set (EarVert V)) := by
        by_contra hn; exact h0 (f.indep J hn)
      apply hI; rw [← hresJ]
      intro u hu v hv huv hadj
      rw [Finset.mem_coe, Finset.mem_filter] at hu hv
      exact hJind (Finset.mem_coe.2 hu.2) (Finset.mem_coe.2 hv.2) (fun h => huv (Sum.inl.inj h)) hadj
    cover := fun v => by
      have hcov : cov gw v = cov f.w (.inl v) := by
        unfold cov gw
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext J; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hv, h⟩ => by subst h; exact (Finset.mem_filter.1 hv).2,
                 fun hv => ⟨res J, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩⟩
        · intro I1 _ I2 _ hne; exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)
      change 1 ≤ cov gw v; rw [hcov]; exact f.cover (.inl v) }
  refine ⟨g, ?_, fun a b => ?_⟩
  · unfold FracColoring.weight; dsimp only [g, gw]
    rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := res) (f := f.w) (fun _ _ => Finset.mem_univ _)]; exact hf
  · unfold eventMass; dsimp only [g, gw]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext J; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
      exact ⟨fun ⟨_, ⟨ha, hb⟩, h⟩ => by subst h; exact ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩,
             fun ⟨ha, hb⟩ => ⟨res J, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩,
               Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩, rfl⟩⟩
    · intro I1 _ I2 _ hne; exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)

/-- Helper: there exists a unit vector `u = unitPt α` strictly distinct from any finite list
of unit vectors (hence `dot u e < 1` for every `e` in the list)! -/
lemma exists_unitPt_avoiding (L : List (ℝ × ℝ))
    (hunit : ∀ e ∈ L, e.1 ^ 2 + e.2 ^ 2 = 1) :
    ∃ α : ℝ, ∀ e ∈ L, (unitPt α).1 * e.1 + (unitPt α).2 * e.2 < 1 := by
  classical
  let a : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  have ha_inj : Function.Injective (fun n => unitPt (a n)) := by
    intro m n h
    have hm1 : 0 < a m := by dsimp [a]; positivity
    have hn1 : 0 < a n := by dsimp [a]; positivity
    have hm2 : a m < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < m + 2 by omega)
    have hn2 : a n < 1 := by dsimp [a]; rw [div_lt_one (by positivity)]; exact_mod_cast (show 1 < n + 2 by omega)
    have hcos : Real.cos (a m) = Real.cos (a n) := congrArg Prod.fst h
    have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
    have haeq : a m = a n := Real.injOn_cos ⟨hm1.le, by linarith⟩ ⟨hn1.le, by linarith⟩ hcos
    have h1 : ((m + 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) :=
      inv_injective (by simpa only [a, one_div] using haeq)
    have h2 : m + 2 = n + 2 := by exact_mod_cast h1
    omega
  have hex : ∃ n : ℕ, unitPt (a n) ∉ L.toFinset := by
    by_contra hall; push Not at hall
    have hle : (Finset.range (L.toFinset.card + 1)).card ≤ L.toFinset.card := by
      calc (Finset.range (L.toFinset.card + 1)).card
          = ((Finset.range (L.toFinset.card + 1)).image (fun n => unitPt (a n))).card :=
            (Finset.card_image_of_injective _ ha_inj).symm
        _ ≤ L.toFinset.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_image.1 hx with ⟨n, _, rfl⟩; exact hall n
    rw [Finset.card_range] at hle; omega
  obtain ⟨n, hn⟩ := hex
  refine ⟨a n, fun e he => ?_⟩
  have hne : unitPt (a n) ≠ e := fun h => hn (List.mem_toFinset.2 (h ▸ he))
  have hu : (unitPt (a n)).1 ^ 2 + (unitPt (a n)).2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have he1 : e.1 ^ 2 + e.2 ^ 2 = 1 := hunit e he
  have hdot_le : (unitPt (a n)).1 * e.1 + (unitPt (a n)).2 * e.2 ≤ 1 := by
    nlinarith [sq_nonneg ((unitPt (a n)).1 - e.1), sq_nonneg ((unitPt (a n)).2 - e.2)]
  apply lt_of_le_of_ne hdot_le
  intro hEq
  have hsq : ((unitPt (a n)).1 - e.1) ^ 2 + ((unitPt (a n)).2 - e.2) ^ 2 = 0 := by linarith
  exact hne (Prod.ext (by nlinarith [sq_nonneg ((unitPt (a n)).1 - e.1), sq_nonneg ((unitPt (a n)).2 - e.2)])
                      (by nlinarith [sq_nonneg ((unitPt (a n)).1 - e.1), sq_nonneg ((unitPt (a n)).2 - e.2)]))

/-- **Half-cone separation lemma**: a point `q` in the cap `B(c + (r/2) • u, r_cap)` cannot equal
a perturbed ray point `p = c + s • e + Δ` (`s ≥ 0`, `‖Δ‖ ≤ r_in`, `dot u e < 1 - 4η`) whenever
`r_cap, r_in ≤ min (r / 8) (η * r / 8)` and `0 < η ≤ 1 / 4`! -/
lemma half_cone_sep {c u e Δ q : ℝ × ℝ} {r η r_cap r_in s : ℝ}
    (hr : 0 < r) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hu : u.1 ^ 2 + u.2 ^ 2 = 1) (he : e.1 ^ 2 + e.2 ^ 2 = 1)
    (hdot : u.1 * e.1 + u.2 * e.2 < 1 - 4 * η)
    (hrc0 : 0 ≤ r_cap) (hrc1 : r_cap ≤ r / 8) (hrc2 : r_cap ≤ η * r / 8)
    (hri0 : 0 ≤ r_in) (hri1 : r_in ≤ r / 8) (hri2 : r_in ≤ η * r / 8)
    (hs : 0 ≤ s) (hΔ : distSq (0, 0) Δ ≤ r_in ^ 2)
    (hq : distSq (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2) q ≤ r_cap ^ 2) :
    (c.1 + s * e.1 + Δ.1, c.2 + s * e.2 + Δ.2) ≠ q := by
  intro hEq
  -- Cauchy-Schwarz helper: `|dot v u| ≤ norm v` when `u` is unit!
  have hcs : ∀ v : ℝ × ℝ, ∀ R : ℝ, 0 ≤ R → distSq (0, 0) v ≤ R ^ 2 →
      |v.1 * u.1 + v.2 * u.2| ≤ R := by
    intro v R hR hv
    have hsq : (v.1 * u.1 + v.2 * u.2) ^ 2 ≤ R ^ 2 := by
      have : (v.1 * u.1 + v.2 * u.2) ^ 2 + (v.1 * u.2 - v.2 * u.1) ^ 2 =
          (v.1 ^ 2 + v.2 ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by ring
      unfold distSq at hv
      nlinarith [sq_nonneg (v.1 * u.2 - v.2 * u.1)]
    rw [abs_le]; constructor <;> nlinarith
  let dq : ℝ × ℝ := (q.1 - (c.1 + (r / 2) * u.1), q.2 - (c.2 + (r / 2) * u.2))
  have hdq_sq : distSq (0, 0) dq ≤ r_cap ^ 2 := by
    unfold distSq at hq ⊢; dsimp only [dq]; linarith
  have hq_dot : r / 2 - r_cap ≤ (q.1 - c.1) * u.1 + (q.2 - c.2) * u.2 := by
    have h1 := (abs_le.1 (hcs dq r_cap hrc0 hdq_sq)).1
    have h2 : (q.1 - c.1) * u.1 + (q.2 - c.2) * u.2 =
        (r / 2) * (u.1 ^ 2 + u.2 ^ 2) + (dq.1 * u.1 + dq.2 * u.2) := by dsimp [dq]; ring
    rw [h2, hu, mul_one]; linarith
  have hq_norm_le : Real.sqrt (distSq c q) ≤ r / 2 + r_cap := by
    have htri := sqrt_distSq_triangle c (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2) q
    have h1 : Real.sqrt (distSq c (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2)) = r / 2 := by
      unfold distSq; dsimp only
      have : (c.1 - (c.1 + r / 2 * u.1)) ^ 2 + (c.2 - (c.2 + r / 2 * u.2)) ^ 2 =
          (r / 2) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      rw [this, hu, mul_one, Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (distSq (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2) q) ≤ r_cap :=
      (Real.sqrt_le_sqrt hq).trans (by rw [Real.sqrt_sq hrc0])
    linarith
  have hq_norm_ge : r / 2 - r_cap ≤ Real.sqrt (distSq c q) := by
    have htri := sqrt_distSq_triangle c q (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2)
    have h1 : Real.sqrt (distSq c (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2)) = r / 2 := by
      unfold distSq; dsimp only
      have : (c.1 - (c.1 + r / 2 * u.1)) ^ 2 + (c.2 - (c.2 + r / 2 * u.2)) ^ 2 =
          (r / 2) ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
      rw [this, hu, mul_one, Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (distSq q (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2)) ≤ r_cap := by
      rw [show distSq q (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2) =
          distSq (c.1 + (r / 2) * u.1, c.2 + (r / 2) * u.2) q by unfold distSq; ring]
      exact (Real.sqrt_le_sqrt hq).trans (by rw [Real.sqrt_sq hrc0])
    linarith
  have hΔ_norm : Real.sqrt (distSq (0, 0) Δ) ≤ r_in :=
    (Real.sqrt_le_sqrt hΔ).trans (by rw [Real.sqrt_sq hri0])
  have hp_norm_le : Real.sqrt (distSq c q) ≤ s + r_in := by
    rw [← hEq]
    have htri := sqrt_distSq_triangle c (c.1 + s * e.1, c.2 + s * e.2) (c.1 + s * e.1 + Δ.1, c.2 + s * e.2 + Δ.2)
    have h1 : Real.sqrt (distSq c (c.1 + s * e.1, c.2 + s * e.2)) = s := by
      unfold distSq; dsimp only
      have : (c.1 - (c.1 + s * e.1)) ^ 2 + (c.2 - (c.2 + s * e.2)) ^ 2 = s ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
      rw [this, he, mul_one, Real.sqrt_sq hs]
    have h2 : distSq (c.1 + s * e.1, c.2 + s * e.2) (c.1 + s * e.1 + Δ.1, c.2 + s * e.2 + Δ.2) =
        distSq (0, 0) Δ := by unfold distSq; dsimp only; ring
    rw [h1, h2] at htri; linarith
  have hp_norm_ge : s - r_in ≤ Real.sqrt (distSq c q) := by
    rw [← hEq]
    have htri := sqrt_distSq_triangle c (c.1 + s * e.1 + Δ.1, c.2 + s * e.2 + Δ.2) (c.1 + s * e.1, c.2 + s * e.2)
    have h1 : Real.sqrt (distSq c (c.1 + s * e.1, c.2 + s * e.2)) = s := by
      unfold distSq; dsimp only
      have : (c.1 - (c.1 + s * e.1)) ^ 2 + (c.2 - (c.2 + s * e.2)) ^ 2 = s ^ 2 * (e.1 ^ 2 + e.2 ^ 2) := by ring
      rw [this, he, mul_one, Real.sqrt_sq hs]
    have h2 : distSq (c.1 + s * e.1 + Δ.1, c.2 + s * e.2 + Δ.2) (c.1 + s * e.1, c.2 + s * e.2) =
        distSq (0, 0) Δ := by unfold distSq; dsimp only; ring
    rw [h1, h2] at htri; linarith
  rcases le_or_gt s (r / 5) with hs_small | hs_big
  · linarith
  · have hΔ_dot : Δ.1 * u.1 + Δ.2 * u.2 ≤ r_in := (abs_le.1 (hcs Δ r_in hri0 hΔ)).2
    have hp_dot : (q.1 - c.1) * u.1 + (q.2 - c.2) * u.2 ≤ s * (1 - 4 * η) + r_in := by
      rw [← hEq]; dsimp only
      have : (c.1 + s * e.1 + Δ.1 - c.1) * u.1 + (c.2 + s * e.2 + Δ.2 - c.2) * u.2 =
          s * (u.1 * e.1 + u.2 * e.2) + (Δ.1 * u.1 + Δ.2 * u.2) := by ring
      rw [this]; nlinarith
    have hq_cone : (1 - η) * Real.sqrt (distSq c q) < (q.1 - c.1) * u.1 + (q.2 - c.2) * u.2 := by
      have : (1 - η) * (r / 2 + r_cap) < r / 2 - r_cap := by nlinarith
      nlinarith
    have hp_cone : (q.1 - c.1) * u.1 + (q.2 - c.2) * u.2 < (1 - η) * Real.sqrt (distSq c q) := by
      have h1 : s * (1 - 4 * η) + r_in < (1 - η) * (s - r_in) := by nlinarith
      nlinarith
    linarith

/-- **Master `M`-local ear-augmented general-position drawing theorem**:
given ANY planar macro-graph `M` of max degree `≤ D_M`, ANY `M`-local micro-graph `G` with
`≤ K` vertices per macro-node, and ANY intra-node non-adjacent veto pair `(a, b)` (`host a = host b`),
there exists a `GeneralDrawing (earGraph G ⊔ edge (.inl a) (.inl b))` such that:
1. Total crossings `Fintype.card (Crossing D) ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM` (`O(|V_M|)`!);
2. The veto edge `(.inl a, .inl b)` is **100% UNCROSSED**;
3. EVERY vertex of `earGraph G` lies in a **100% UNCROSSED** ear triangle `(v, (v,0), (v,1))`! -/
theorem localGraph_generalDrawing_with_ears
    {M : SimpleGraph VM} (hMplan : IsPlanar M) (D_M : ℕ) [DecidableRel M.Adj]
    (hMdeg : ∀ u : VM, M.degree u ≤ D_M)
    {G : SimpleGraph V} (host : V → VM) (K : ℕ)
    (hlocal : ∀ x y : V, G.Adj x y → host x = host y ∨ M.Adj (host x) (host y))
    (hfiber : ∀ u : VM, (Finset.univ.filter fun x : V => host x = u).card ≤ K)
    (a b : V) (hab : a ≠ b) (hnadj : ¬ G.Adj a b) (hhost_ab : host a = host b) :
    ∃ D : GeneralDrawing (earGraph G ⊔ edge (.inl a) (.inl b)),
      Fintype.card (Crossing D) ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM ∧
      (∀ e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)),
        ({e.1.1, e.1.2} : Finset (EarVert V)) = {.inl a, .inl b} →
        (edgeCrossings D e).card = 0) ∧
      (∀ p : EarVert V, ∃ x y : EarVert V,
        (earGraph G).Adj p x ∧ (earGraph G).Adj x y ∧ (earGraph G).Adj y p ∧
        ∀ e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)),
          ({e.1.1, e.1.2} : Finset (EarVert V)) = {p, x} ∨
          ({e.1.1, e.1.2} : Finset (EarVert V)) = {x, y} ∨
          ({e.1.1, e.1.2} : Finset (EarVert V)) = {y, p} →
          (edgeCrossings D e).card = 0) := by
  classical
  obtain ⟨posM, hposM⟩ := hMplan
  -- Step 1: Choose `εM > 0` so every pair of vertex-disjoint macro-segments is separated by `> 4 * εM`!
  let isMacroSeg (uv : VM × VM) : Prop := uv.1 = uv.2 ∨ M.Adj uv.1 uv.2
  have hmacro_disj : ∀ (p1 p2 : VM × VM), isMacroSeg p1 → isMacroSeg p2 →
      p1.1 ≠ p2.1 → p1.1 ≠ p2.2 → p1.2 ≠ p2.1 → p1.2 ≠ p2.2 →
      Disjoint (ClosedSeg (posM p1.1) (posM p1.2)) (ClosedSeg (posM p2.1) (posM p2.2)) := by
    intro ⟨u1, v1⟩ ⟨u2, v2⟩ h1 h2 d1 d2 d3 d4
    have hpt : ∀ u : VM, ClosedSeg (posM u) (posM u) = {posM u} := fun u => by
      ext p; simp only [ClosedSeg, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, _, _, rfl⟩; unfold segPoint; ext <;> (dsimp only; ring)
      · rintro rfl; exact ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> (dsimp only; ring)⟩
    dsimp only [isMacroSeg] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rw [hpt, hpt, Set.disjoint_singleton]; exact fun h => d1 (hposM.1 h)
    · rw [hpt, Set.disjoint_singleton_left]; exact hposM.2.1 u2 v2 u1 h2 d1 d2
    · rw [hpt, Set.disjoint_singleton_right]; exact hposM.2.1 u1 v1 u2 h1 d1.symm d3.symm
    · exact hposM.2.2 u1 v1 u2 v2 h1 h2 d1 d2 d3 d4
  let macroBound : (VM × VM) × (VM × VM) → ℝ := fun ⟨p1, p2⟩ =>
    if h : isMacroSeg p1 ∧ isMacroSeg p2 ∧ p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2 then
      Real.sqrt (Classical.choose (exists_distSq_pos_segs (hmacro_disj p1 p2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))) / 4
    else 1
  have hmacro_bpos : ∀ x, 0 < macroBound x := fun ⟨p1, p2⟩ => by
    dsimp only [macroBound]; split_ifs with h
    · exact div_pos (Real.sqrt_pos.2 (Classical.choose_spec (exists_distSq_pos_segs
        (hmacro_disj p1 p2 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2))).1) (by norm_num)
    · exact one_pos
  obtain ⟨εM, hεM_pos, hεM_lt⟩ := exists_pos_lt_all macroBound hmacro_bpos
  have hεM_sep : ∀ (u1 v1 u2 v2 : VM),
      (u1 = v1 ∨ M.Adj u1 v1) → (u2 = v2 ∨ M.Adj u2 v2) →
      u1 ≠ u2 → u1 ≠ v2 → v1 ≠ u2 → v1 ≠ v2 →
      ∀ p1 ∈ ClosedSeg (posM u1) (posM v1), ∀ p2 ∈ ClosedSeg (posM u2) (posM v2),
        4 * εM < Real.sqrt (distSq p1 p2) := by
    intro u1 v1 u2 v2 h1 h2 d1 d2 d3 d4 p1 hp1 p2 hp2
    have hlt := hεM_lt ((u1, v1), (u2, v2))
    dsimp only [macroBound] at hlt
    have hc : isMacroSeg (u1, v1) ∧ isMacroSeg (u2, v2) ∧ u1 ≠ u2 ∧ u1 ≠ v2 ∧ v1 ≠ u2 ∧ v1 ≠ v2 :=
      ⟨h1, h2, d1, d2, d3, d4⟩
    rw [dite_eq_left hc] at hlt
    have hsp := (Classical.choose_spec (exists_distSq_pos_segs (hmacro_disj (u1, v1) (u2, v2) h1 h2 d1 d2 d3 d4))).2 p1 hp1 p2 hp2
    have hsq := Real.sqrt_le_sqrt hsp; linarith
  -- Step 2: Pick an empty cap direction `uCap` at `u₀ := host a (= host b)` avoiding all `M`-neighbor rays!
  set u₀ := host a
  let nbrList : List VM := (M.neighborFinset u₀).toList
  let mDir (u w : VM) : ℝ × ℝ :=
    let L := Real.sqrt (distSq (posM u) (posM w))
    (((posM w).1 - (posM u).1) / L, ((posM w).2 - (posM u).2) / L)
  have hmDir_unit : ∀ u w : VM, u ≠ w → (mDir u w).1 ^ 2 + (mDir u w).2 ^ 2 = 1 := by
    intro u w hne; unfold mDir
    have hd : 0 < distSq (posM u) (posM w) := distSq_pos_of_ne (fun h => hne (hposM.1 h))
    have hs : Real.sqrt (distSq (posM u) (posM w)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    field_simp [hs]; rw [Real.sq_sqrt hd.le]; unfold distSq; ring
  obtain ⟨αCap, hαCap⟩ := exists_unitPt_avoiding (nbrList.map fun w => mDir u₀ w) (by
    intro e he; rcases List.mem_map.1 he with ⟨w, hw, rfl⟩
    exact hmDir_unit u₀ w (M.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 (Finset.mem_toList.1 hw))))
  let uCap : ℝ × ℝ := unitPt αCap
  have huCap_unit : uCap.1 ^ 2 + uCap.2 ^ 2 = 1 := Real.cos_sq_add_sin_sq αCap
  let capGap : VM → ℝ := fun w =>
    if h : M.Adj u₀ w then (1 - (uCap.1 * (mDir u₀ w).1 + uCap.2 * (mDir u₀ w).2)) / 4 else 1
  have hcapGap_pos : ∀ w, 0 < capGap w := fun w => by
    unfold capGap; split_ifs with h
    · have hw : w ∈ nbrList := Finset.mem_toList.2 ((SimpleGraph.mem_neighborFinset _ _ _).2 h)
      linarith [hαCap (mDir u₀ w) (List.mem_map.2 ⟨w, hw, rfl⟩)]
    · exact one_pos
  obtain ⟨η0, hη0_pos, hη0_lt⟩ := exists_pos_lt_all capGap hcapGap_pos
  let η : ℝ := min η0 (1 / 4)
  have hη_pos : 0 < η := lt_min hη0_pos (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_dot : ∀ w : VM, M.Adj u₀ w → uCap.1 * (mDir u₀ w).1 + uCap.2 * (mDir u₀ w).2 < 1 - 4 * η := by
    intro w hw
    have h1 : η < capGap w := lt_of_le_of_lt (min_le_left _ _) (hη0_lt w)
    dsimp only [capGap] at h1; rw [dite_eq_left hw] at h1; linarith
  -- Step 3: Place vertices of `G` in `GeneralPos fG` inside `B(centerG v, radG v)`!
  let r_in : ℝ := min (εM / 8) (η * εM / 8)
  have hr_in_pos : 0 < r_in := lt_min (by positivity) (by positivity)
  let r_cap : ℝ := r_in / 2
  have hr_cap_pos : 0 < r_cap := by dsimp only [r_cap]; linarith
  let capCenter : ℝ × ℝ := ((posM u₀).1 + (εM / 2) * uCap.1, (posM u₀).2 + (εM / 2) * uCap.2)
  let centerG (v : V) : ℝ × ℝ := if v = a ∨ v = b then capCenter else posM (host v)
  let radG (v : V) : ℝ := if v = a ∨ v = b then r_cap else r_in
  have hradG_pos : ∀ v, 0 < radG v := fun v => by dsimp [radG]; split_ifs <;> assumption
  obtain ⟨fG, hfG_gp, hfG_dist⟩ := exists_generalPos_in_balls centerG radG hradG_pos
  -- Check that EVERY vertex `v : V` lies within `εM` of `posM (host v)`!
  have hfG_in_ball : ∀ v : V, Real.sqrt (distSq (posM (host v)) (fG v)) < εM := by
    intro v
    have hd := hfG_dist v
    by_cases hv : v = a ∨ v = b
    · have hhv : host v = u₀ := by rcases hv with rfl | rfl <;> [rfl; exact hhost_ab.symm]
      rw [hhv]; dsimp only [centerG, radG] at hd; simp only [hv, ↓reduceIte] at hd
      have htri := sqrt_distSq_triangle (posM u₀) capCenter (fG v)
      have h1 : Real.sqrt (distSq (posM u₀) capCenter) = εM / 2 := by
        unfold distSq capCenter; dsimp only
        have : ((posM u₀).1 - ((posM u₀).1 + εM / 2 * uCap.1)) ^ 2 + ((posM u₀).2 - ((posM u₀).2 + εM / 2 * uCap.2)) ^ 2 =
            (εM / 2) ^ 2 * (uCap.1 ^ 2 + uCap.2 ^ 2) := by ring
        rw [this, huCap_unit, mul_one, Real.sqrt_sq (by linarith)]
      have h2 : Real.sqrt (distSq capCenter (fG v)) < r_cap := by
        rw [← Real.sqrt_sq hr_cap_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) hd
      have hr1 : r_in ≤ εM / 8 := min_le_left _ _
      dsimp only [r_cap] at h2; linarith
    · dsimp only [centerG, radG] at hd; simp only [hv, ↓reduceIte] at hd
      have h2 : Real.sqrt (distSq (posM (host v)) (fG v)) < r_in := by
        rw [← Real.sqrt_sq hr_in_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) hd
      have hr1 : r_in ≤ εM / 8 := min_le_left _ _
      linarith
  -- Helper: convexity of `distSq` to a segment: if `dist(x, x0) < R` and `dist(y, y0) < R`, then
  -- `dist(segPoint x y t, segPoint x0 y0 t) < R`!
  have hseg_shift : ∀ (x y x0 y0 : ℝ × ℝ) (t R : ℝ), 0 ≤ t → t ≤ 1 →
      Real.sqrt (distSq x0 x) < R → Real.sqrt (distSq y0 y) < R →
      Real.sqrt (distSq (segPoint x0 y0 t) (segPoint x y t)) < R := by
    intro x y x0 y0 t R ht0 ht1 hx hy
    have hR : 0 < R := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
    have hdiff : distSq (segPoint x0 y0 t) (segPoint x y t) =
        distSq (0, 0) ((1 - t) * (x.1 - x0.1) + t * (y.1 - y0.1),
                       (1 - t) * (x.2 - x0.2) + t * (y.2 - y0.2)) := by
      unfold distSq segPoint; dsimp only; ring
    rw [hdiff]
    have htri := sqrt_distSq_triangle (0, 0) ((1 - t) * (x.1 - x0.1), (1 - t) * (x.2 - x0.2))
      ((1 - t) * (x.1 - x0.1) + t * (y.1 - y0.1), (1 - t) * (x.2 - x0.2) + t * (y.2 - y0.2))
    have h1 : Real.sqrt (distSq (0, 0) ((1 - t) * (x.1 - x0.1), (1 - t) * (x.2 - x0.2))) =
        (1 - t) * Real.sqrt (distSq x0 x) := by
      have : distSq (0, 0) ((1 - t) * (x.1 - x0.1), (1 - t) * (x.2 - x0.2)) = (1 - t) ^ 2 * distSq x0 x := by
        unfold distSq; dsimp only; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (distSq ((1 - t) * (x.1 - x0.1), (1 - t) * (x.2 - x0.2))
        ((1 - t) * (x.1 - x0.1) + t * (y.1 - y0.1), (1 - t) * (x.2 - x0.2) + t * (y.2 - y0.2))) =
        t * Real.sqrt (distSq y0 y) := by
      have : distSq ((1 - t) * (x.1 - x0.1), (1 - t) * (x.2 - x0.2))
          ((1 - t) * (x.1 - x0.1) + t * (y.1 - y0.1), (1 - t) * (x.2 - x0.2) + t * (y.2 - y0.2)) =
          t ^ 2 * distSq y0 y := by unfold distSq; dsimp only; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0]
    rw [h1, h2] at htri
    have hsum : (1 - t) * Real.sqrt (distSq x0 x) + t * Real.sqrt (distSq y0 y) < (1 - t) * R + t * R := by
      by_cases ht0' : t = 0
      · subst ht0'; simpa using hx
      · have : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
        nlinarith
    linarith
  -- Step 4: Verify that in `fG`, EVERY edge `(x, y)` of `G` with `{x, y} ∩ {a, b} = ∅` is DISJOINT from `ClosedSeg (fG a) (fG b)`!
  have hab_uncrossed_G : ∀ x y : V, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      Disjoint (ClosedSeg (fG a) (fG b)) (ClosedSeg (fG x) (fG y)) := by
    intro x y hxy hxa hxb hya hyb
    rw [Set.disjoint_left]
    rintro q ⟨tq, htq0, htq1, rfl⟩ ⟨tp, htp0, htp1, hpq⟩
    have hqa : Real.sqrt (distSq capCenter (fG a)) < r_cap := by
      have := hfG_dist a; dsimp [centerG, radG] at this; simp at this
      rw [← Real.sqrt_sq hr_cap_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) this
    have hqb : Real.sqrt (distSq capCenter (fG b)) < r_cap := by
      have := hfG_dist b; dsimp [centerG, radG] at this; simp at this
      rw [← Real.sqrt_sq hr_cap_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) this
    have hq_cap : distSq capCenter (segPoint (fG a) (fG b) tq) ≤ r_cap ^ 2 := by
      have h1 := hseg_shift (fG a) (fG b) capCenter capCenter tq r_cap htq0 htq1 hqa hqb
      have hcc : segPoint capCenter capCenter tq = capCenter := by unfold segPoint; ext <;> (dsimp only; ring)
      rw [hcc] at h1
      have hle : Real.sqrt (distSq capCenter (segPoint (fG a) (fG b) tq)) ≤ r_cap := h1.le
      have := sq_le_sq' (by linarith [Real.sqrt_nonneg (distSq capCenter (segPoint (fG a) (fG b) tq))]) hle
      rwa [Real.sq_sqrt (distSq_nonneg _ _)] at this
    have hfx : Real.sqrt (distSq (posM (host x)) (fG x)) < r_in := by
      have := hfG_dist x; dsimp [centerG, radG] at this; simp [hxa, hxb] at this
      rw [← Real.sqrt_sq hr_in_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) this
    have hfy : Real.sqrt (distSq (posM (host y)) (fG y)) < r_in := by
      have := hfG_dist y; dsimp [centerG, radG] at this; simp [hya, hyb] at this
      rw [← Real.sqrt_sq hr_in_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) this
    by_cases hx0 : host x = u₀
    · by_cases hy0 : host y = u₀
      · -- Both `x, y` inside `B(posM u₀, r_in)`: `dist(posM u₀, q) < r_in ≤ εM/8`, while `dist(posM u₀, q) ≥ εM/2 - r_cap ≥ 7εM/16`!
        rw [hx0] at hfx; rw [hy0] at hfy
        have h1 := hseg_shift (fG x) (fG y) (posM u₀) (posM u₀) tp r_in htp0 htp1 hfx hfy
        have hcc : segPoint (posM u₀) (posM u₀) tp = posM u₀ := by unfold segPoint; ext <;> (dsimp only; ring)
        rw [hcc, ← hpq] at h1
        have htri := sqrt_distSq_triangle (posM u₀) (segPoint (fG a) (fG b) tq) capCenter
        have h2 : Real.sqrt (distSq (posM u₀) capCenter) = εM / 2 := by
          unfold distSq capCenter; dsimp only
          have : ((posM u₀).1 - ((posM u₀).1 + εM / 2 * uCap.1)) ^ 2 + ((posM u₀).2 - ((posM u₀).2 + εM / 2 * uCap.2)) ^ 2 =
              (εM / 2) ^ 2 * (uCap.1 ^ 2 + uCap.2 ^ 2) := by ring
          rw [this, huCap_unit, mul_one, Real.sqrt_sq (by linarith)]
        have h3 : Real.sqrt (distSq (segPoint (fG a) (fG b) tq) capCenter) ≤ r_cap := by
          rw [show distSq (segPoint (fG a) (fG b) tq) capCenter = distSq capCenter (segPoint (fG a) (fG b) tq) by unfold distSq; ring]
          exact (Real.sqrt_le_sqrt hq_cap).trans (by rw [Real.sqrt_sq hr_cap_pos.le])
        have hr1 : r_in ≤ εM / 8 := min_le_left _ _
        dsimp only [r_cap] at h3; linarith
      · -- `host x = u₀`, `host y = w ≠ u₀` (`M.Adj u₀ w`): apply `half_cone_sep`!
        have hadjM : M.Adj u₀ (host y) := (hlocal x y hxy).resolve_left (by rw [hx0]; exact Ne.symm hy0) |> fun h => hx0 ▸ h
        rw [hx0] at hfx
        have hΔ_lt := hseg_shift (fG x) (fG y) (posM u₀) (posM (host y)) tp r_in htp0 htp1 hfx hfy
        let Δ : ℝ × ℝ := (segPoint (fG x) (fG y) tp - segPoint (posM u₀) (posM (host y)) tp)
        have hΔ_sq : distSq (0, 0) Δ ≤ r_in ^ 2 := by
          have hEq : distSq (0, 0) Δ = distSq (segPoint (posM u₀) (posM (host y)) tp) (segPoint (fG x) (fG y) tp) := by
            unfold distSq Δ; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [hEq]
          have hle := hΔ_lt.le
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (distSq (segPoint (posM u₀) (posM (host y)) tp) (segPoint (fG x) (fG y) tp))]) hle
          rwa [Real.sq_sqrt (distSq_nonneg _ _)] at this
        let L := Real.sqrt (distSq (posM u₀) (posM (host y)))
        have hL_pos : 0 < L := Real.sqrt_pos.2 (distSq_pos_of_ne (fun h => M.ne_of_adj hadjM (hposM.1 h)))
        have hpt_form : segPoint (fG x) (fG y) tp =
            ((posM u₀).1 + (tp * L) * (mDir u₀ (host y)).1 + Δ.1,
             (posM u₀).2 + (tp * L) * (mDir u₀ (host y)).2 + Δ.2) := by
          have hL_ne : Real.sqrt (distSq (posM u₀) (posM (host y))) ≠ 0 := hL_pos.ne'
          unfold Δ segPoint mDir; dsimp only [L, Prod.fst_sub, Prod.snd_sub]
          ext <;> (dsimp only; field_simp [hL_ne]; ring)
        exact half_cone_sep hεM_pos hη_pos hη_le huCap_unit (hmDir_unit u₀ (host y) (M.ne_of_adj hadjM))
          (hη_dot (host y) hadjM) hr_cap_pos.le (by dsimp only [r_cap]; have : r_in ≤ εM / 8 := min_le_left _ _; linarith)
          (by dsimp only [r_cap]; have : r_in ≤ η * εM / 8 := min_le_right _ _; linarith)
          hr_in_pos.le (min_le_left _ _) (min_le_right _ _) (mul_nonneg htp0 hL_pos.le) hΔ_sq hq_cap
          (hpt_form.symm.trans hpq.symm)
    · by_cases hy0 : host y = u₀
      · -- Symmetric: `host y = u₀`, `host x = w ≠ u₀` (`M.Adj u₀ w`)!
        have hadjM : M.Adj u₀ (host x) := M.symm.symm _ _ ((hlocal x y hxy).resolve_left (by rw [hy0]; exact hx0) |> fun h => hy0 ▸ h)
        rw [hy0] at hfy
        have hΔ_lt := hseg_shift (fG y) (fG x) (posM u₀) (posM (host x)) (1 - tp) r_in (by linarith) (by linarith) hfy hfx
        have hsym_eq : segPoint (fG y) (fG x) (1 - tp) = segPoint (fG x) (fG y) tp := by unfold segPoint; ext <;> (dsimp only; ring)
        let Δ : ℝ × ℝ := (segPoint (fG y) (fG x) (1 - tp) - segPoint (posM u₀) (posM (host x)) (1 - tp))
        have hΔ_sq : distSq (0, 0) Δ ≤ r_in ^ 2 := by
          have hEq : distSq (0, 0) Δ = distSq (segPoint (posM u₀) (posM (host x)) (1 - tp)) (segPoint (fG y) (fG x) (1 - tp)) := by
            unfold distSq Δ; dsimp only [Prod.fst_sub, Prod.snd_sub]; ring
          rw [hEq]
          have hle := hΔ_lt.le
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (distSq (segPoint (posM u₀) (posM (host x)) (1 - tp)) (segPoint (fG y) (fG x) (1 - tp)))]) hle
          rwa [Real.sq_sqrt (distSq_nonneg _ _)] at this
        let L := Real.sqrt (distSq (posM u₀) (posM (host x)))
        have hL_pos : 0 < L := Real.sqrt_pos.2 (distSq_pos_of_ne (fun h => M.ne_of_adj hadjM (hposM.1 h)))
        have hpt_form : segPoint (fG y) (fG x) (1 - tp) =
            ((posM u₀).1 + ((1 - tp) * L) * (mDir u₀ (host x)).1 + Δ.1,
             (posM u₀).2 + ((1 - tp) * L) * (mDir u₀ (host x)).2 + Δ.2) := by
          have hL_ne : Real.sqrt (distSq (posM u₀) (posM (host x))) ≠ 0 := hL_pos.ne'
          unfold Δ segPoint mDir; dsimp only [L, Prod.fst_sub, Prod.snd_sub]
          ext <;> (dsimp only; field_simp [hL_ne]; ring)
        exact half_cone_sep hεM_pos hη_pos hη_le huCap_unit (hmDir_unit u₀ (host x) (M.ne_of_adj hadjM))
          (hη_dot (host x) hadjM) hr_cap_pos.le (by dsimp only [r_cap]; have : r_in ≤ εM / 8 := min_le_left _ _; linarith)
          (by dsimp only [r_cap]; have : r_in ≤ η * εM / 8 := min_le_right _ _; linarith)
          hr_in_pos.le (min_le_left _ _) (min_le_right _ _) (mul_nonneg (by linarith) hL_pos.le) hΔ_sq hq_cap
          (hpt_form.symm.trans (hsym_eq.trans hpq.symm))
      · -- Neither `host x` nor `host y` equals `u₀`: separated by `> 4 * εM`!
        have hsep := hεM_sep u₀ u₀ (host x) (host y) (Or.inl rfl) (hlocal x y hxy)
          (Ne.symm hx0) (Ne.symm hy0) (Ne.symm hx0) (Ne.symm hy0)
          (posM u₀) ⟨0, le_rfl, zero_le_one, by unfold segPoint; ext <;> (dsimp only; ring)⟩
          (segPoint (posM (host x)) (posM (host y)) tp) ⟨tp, htp0, htp1, rfl⟩
        have h1 := hseg_shift (fG x) (fG y) (posM (host x)) (posM (host y)) tp r_in htp0 htp1 hfx hfy
        have h2 := hseg_shift (fG a) (fG b) (posM u₀) (posM u₀) tq εM htq0 htq1
          (hfG_in_ball a) (hhost_ab ▸ hfG_in_ball b)
        have hcc : segPoint (posM u₀) (posM u₀) tq = posM u₀ := by unfold segPoint; ext <;> (dsimp only; ring)
        rw [hcc] at h2; rw [← hpq] at h1
        have htri := sqrt_distSq_triangle (posM u₀) (segPoint (fG a) (fG b) tq) (segPoint (posM (host x)) (posM (host y)) tp)
        rw [show distSq (segPoint (fG a) (fG b) tq) (segPoint (posM (host x)) (posM (host y)) tp) =
            distSq (segPoint (posM (host x)) (posM (host y)) tp) (segPoint (fG a) (fG b) tq) by unfold distSq; ring] at htri
        have hr1 : r_in ≤ εM / 8 := min_le_left _ _
        linarith
  -- Step 5: Choose safe ear balls & directions around every `fG v` and extend `fG` to `EarVert V`!
  let gDir (v w : V) : ℝ × ℝ :=
    let L := Real.sqrt (distSq (fG v) (fG w))
    (((fG w).1 - (fG v).1) / L, ((fG w).2 - (fG v).2) / L)
  have hgDir_unit : ∀ v w : V, v ≠ w → (gDir v w).1 ^ 2 + (gDir v w).2 ^ 2 = 1 := by
    intro v w hne; unfold gDir
    have hd : 0 < distSq (fG v) (fG w) := distSq_pos_of_ne (fun h => hne (hfG_gp.inj h))
    have hs : Real.sqrt (distSq (fG v) (fG w)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    field_simp [hs]; rw [Real.sq_sqrt hd.le]; unfold distSq; ring
  have hex_earDir : ∀ v : V, ∃ α : ℝ, ∀ w : V, w ≠ v →
      (unitPt α).1 * (gDir v w).1 + (unitPt α).2 * (gDir v w).2 < 1 := by
    intro v
    let others : List V := ((Finset.univ : Finset V).erase v).toList
    obtain ⟨α, hα⟩ := exists_unitPt_avoiding (others.map fun w => gDir v w) (by
      intro e he; rcases List.mem_map.1 he with ⟨w, hw, rfl⟩
      exact hgDir_unit v w (Finset.mem_erase.1 (Finset.mem_toList.1 hw)).1.symm)
    refine ⟨α, fun w hw => hα (gDir v w) (List.mem_map.2 ⟨w, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩), rfl⟩)⟩
  choose αEar hαEar using hex_earDir
  let uEar (v : V) : ℝ × ℝ := unitPt (αEar v)
  have huEar_unit : ∀ v : V, (uEar v).1 ^ 2 + (uEar v).2 ^ 2 = 1 := fun v => Real.cos_sq_add_sin_sq _
  -- Positive cone gap `ηEar > 0` for ALL `v ≠ w`:
  let earGap : V × V → ℝ := fun ⟨v, w⟩ =>
    if h : w ≠ v then (1 - ((uEar v).1 * (gDir v w).1 + (uEar v).2 * (gDir v w).2)) / 4 else 1
  have hearGap_pos : ∀ x, 0 < earGap x := fun ⟨v, w⟩ => by
    dsimp only [earGap]; split_ifs with h
    · linarith [hαEar v w h]
    · exact one_pos
  obtain ⟨ηE0, hηE0_pos, hηE0_lt⟩ := exists_pos_lt_all earGap hearGap_pos
  let ηE : ℝ := min ηE0 (1 / 4)
  have hηE_pos : 0 < ηE := lt_min hηE0_pos (by norm_num)
  have hηE_le : ηE ≤ 1 / 4 := min_le_right _ _
  have hηE_dot : ∀ v w : V, w ≠ v → (uEar v).1 * (gDir v w).1 + (uEar v).2 * (gDir v w).2 < 1 - 4 * ηE := by
    intro v w hne
    have h1 : ηE < earGap (v, w) := lt_of_le_of_lt (min_le_left _ _) (hηE0_lt (v, w))
    dsimp only [earGap] at h1; rw [dite_eq_left hne] at h1; linarith
  -- Choose uniform ear radius `rEar > 0` smaller than 1/4 of ALL vertex-to-vertex and vertex-to-non-incident-edge distances in `fG`!
  let earVertBound : V × V → ℝ := fun ⟨v, w⟩ =>
    if h : v = w then 1 else Real.sqrt (distSq (fG v) (fG w)) / 4
  have hearV_pos : ∀ x, 0 < earVertBound x := fun ⟨v, w⟩ => by
    dsimp only [earVertBound]; split_ifs with h
    · exact one_pos
    · exact div_pos (Real.sqrt_pos.2 (distSq_pos_of_ne (fun e => h (hfG_gp.inj e)))) (by norm_num)
  have hnot_on : ∀ (x y v : V), x ≠ y → v ≠ x → v ≠ y → fG v ∉ ClosedSeg (fG x) (fG y) := by
    intro x y v hxy hvx hvy ⟨t, _, _, hpt⟩
    apply hfG_gp.noncol x y v hxy hvx.symm hvy.symm
    rw [hpt]; unfold crossR segPoint; ring
  let earEdgeBound : (V × V) × V → ℝ := fun ⟨⟨x, y⟩, v⟩ =>
    if h : x ≠ y ∧ v ≠ x ∧ v ≠ y then
      Real.sqrt (Classical.choose (exists_distSq_pos_seg (hnot_on x y v h.1 h.2.1 h.2.2))) / 4
    else 1
  have hearE_pos : ∀ x, 0 < earEdgeBound x := fun ⟨⟨x, y⟩, v⟩ => by
    dsimp only [earEdgeBound]; split_ifs with h
    · exact div_pos (Real.sqrt_pos.2 (Classical.choose_spec (exists_distSq_pos_seg (hnot_on x y v h.1 h.2.1 h.2.2))).1) (by norm_num)
    · exact one_pos
  obtain ⟨rE1, hrE1, hrE1_lt⟩ := exists_pos_lt_all earVertBound hearV_pos
  obtain ⟨rE2, hrE2, hrE2_lt⟩ := exists_pos_lt_all earEdgeBound hearE_pos
  let rEar : ℝ := min rE1 rE2
  have hrEar_pos : 0 < rEar := lt_min hrE1 hrE2
  have hrEar_vv : ∀ v w : V, v ≠ w → 4 * rEar < Real.sqrt (distSq (fG v) (fG w)) := by
    intro v w hne
    have h1 : rEar < earVertBound (v, w) := lt_of_le_of_lt (min_le_left _ _) (hrE1_lt (v, w))
    dsimp only [earVertBound] at h1; rw [dite_eq_right hne] at h1; linarith
  have hrEar_ve : ∀ (x y v : V), x ≠ y → v ≠ x → v ≠ y →
      ∀ p ∈ ClosedSeg (fG x) (fG y), 4 * rEar < Real.sqrt (distSq (fG v) p) := by
    intro x y v hxy hvx hvy p hp
    have h1 : rEar < earEdgeBound ((x, y), v) := lt_of_le_of_lt (min_le_right _ _) (hrE2_lt ((x, y), v))
    dsimp only [earEdgeBound] at h1
    have hc : x ≠ y ∧ v ≠ x ∧ v ≠ y := ⟨hxy, hvx, hvy⟩
    rw [dite_eq_left hc] at h1
    have hsp := (Classical.choose_spec (exists_distSq_pos_seg (hnot_on x y v hxy hvx hvy))).2 p hp
    have hsq := Real.sqrt_le_sqrt hsp; linarith
  -- Extend `fG` to `EarVert V = V ⊕ (V × Fin 2)` placing `(v, k)` inside `B(fG v + (rEar/2) • uEar v, rEarSub)`!
  let rEarSub : ℝ := min (rEar / 8) (ηE * rEar / 8)
  have hrEarSub_pos : 0 < rEarSub := lt_min (by positivity) (by positivity)
  let earCenter (vk : V × Fin 2) : ℝ × ℝ :=
    ((fG vk.1).1 + (rEar / 2) * (uEar vk.1).1, (fG vk.1).2 + (rEar / 2) * (uEar vk.1).2)
  obtain ⟨fAll, hfAll_gp, hfAll_inl, hfAll_ear⟩ :=
    extend_generalPos_in_balls hfG_gp earCenter (fun _ => rEarSub) (fun _ => hrEarSub_pos)
  let Gplus : SimpleGraph (EarVert V) := earGraph G ⊔ edge (.inl a) (.inl b)
  let D : GeneralDrawing Gplus := hfAll_gp.toDrawing
  -- Step 6: Prove EVERY ear edge `(v, (v,k))` and `((v,0), (v,1))` is 100% UNCROSSED in `D`!
  have hear_in_ball : ∀ (v : V) (k : Fin 2), Real.sqrt (distSq (fG v) (D.pos (.inr (v, k)))) < rEar := by
    intro v k
    have htri := sqrt_distSq_triangle (fG v) (earCenter (v, k)) (fAll (.inr (v, k)))
    have h1 : Real.sqrt (distSq (fG v) (earCenter (v, k))) = rEar / 2 := by
      unfold distSq earCenter; dsimp only
      have : ((fG v).1 - ((fG v).1 + rEar / 2 * (uEar v).1)) ^ 2 + ((fG v).2 - ((fG v).2 + rEar / 2 * (uEar v).2)) ^ 2 =
          (rEar / 2) ^ 2 * ((uEar v).1 ^ 2 + (uEar v).2 ^ 2) := by ring
      rw [this, huEar_unit v, mul_one, Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (distSq (earCenter (v, k)) (fAll (.inr (v, k)))) < rEarSub := by
      rw [← Real.sqrt_sq hrEarSub_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) (hfAll_ear (v, k))
    have h3 : rEarSub ≤ rEar / 8 := min_le_left _ _
    change Real.sqrt (distSq (fG v) (fAll (.inr (v, k)))) < rEar
    linarith
  have hear_seg_in_ball : ∀ (v : V) (x y : EarVert V),
      (x = .inl v ∨ x = .inr (v, 0) ∨ x = .inr (v, 1)) →
      (y = .inl v ∨ y = .inr (v, 0) ∨ y = .inr (v, 1)) →
      ∀ p ∈ ClosedSeg (D.pos x) (D.pos y), Real.sqrt (distSq (fG v) p) < rEar := by
    intro v x y hx hy p ⟨t, ht0, ht1, hp⟩
    rw [hp]
    have hpt_lt : ∀ z : EarVert V, (z = .inl v ∨ z = .inr (v, 0) ∨ z = .inr (v, 1)) →
        Real.sqrt (distSq (fG v) (D.pos z)) < rEar := by
      rintro z (rfl | rfl | rfl)
      · change Real.sqrt (distSq (fG v) (fAll (.inl v))) < rEar
        rw [hfAll_inl]; unfold distSq; simp [hrEar_pos]
      · exact hear_in_ball v 0
      · exact hear_in_ball v 1
    have h1 := hseg_shift (D.pos x) (D.pos y) (fG v) (fG v) t rEar ht0 ht1 (hpt_lt x hx) (hpt_lt y hy)
    have hcc : segPoint (fG v) (fG v) t = fG v := by unfold segPoint; ext <;> (dsimp only; ring)
    rwa [hcc] at h1
  -- Key lemma: NO edge of `Gplus` containing an ear vertex `.inr (v, k)` crosses ANY disjoint edge of `Gplus`!
  have hear_edge_uncrossed : ∀ (e : DirEdge Gplus),
      (∃ v k, e.1.1 = .inr (v, k) ∨ e.1.2 = .inr (v, k)) →
      (edgeCrossings D e).card = 0 := by
    intro e ⟨v, k, hv_e⟩
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    -- Let `e'` be the OTHER edge of crossing `c` (disjoint from `e`, and intersecting `e` at `q = crossPt D c`!).
    have hm : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hc).2
    have hex_other : ∃ e' : DirEdge Gplus, DisjDirEdges e e' ∧
        ∃ p : ℝ × ℝ, p ∈ ClosedSeg (D.pos e.1.1) (D.pos e.1.2) ∧
                     p ∈ ClosedSeg (D.pos e'.1.1) (D.pos e'.1.2) := by
      have hnd := c.2.2.2; rw [Set.not_disjoint_iff] at hnd
      rcases hm with h1 | h2
      · obtain ⟨p, hp1, hp2⟩ := hnd
        exact ⟨c.1.2, h1 ▸ c.2.2.1, p, h1 ▸ hp1, hp2⟩
      · obtain ⟨p, hp1, hp2⟩ := hnd
        have hd := c.2.2.1
        exact ⟨c.1.1, h2 ▸ ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩, p, h2 ▸ hp2, hp1⟩
    obtain ⟨e', hdisj, p, hp_e, hp_e'⟩ := hex_other
    -- Both endpoints of `e` belong to `{.inl v, .inr (v, 0), .inr (v, 1)}`!
    have he_in_v : (e.1.1 = .inl v ∨ e.1.1 = .inr (v, 0) ∨ e.1.1 = .inr (v, 1)) ∧
                   (e.1.2 = .inl v ∨ e.1.2 = .inr (v, 0) ∨ e.1.2 = .inr (v, 1)) := by
      have hadj : (earGraph G).Adj e.1.1 e.1.2 := by
        rcases e.2.1 with h | ⟨hpair, _⟩
        · exact h
        · exfalso
          dsimp only [Sym2.ToRel] at hpair; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
          rcases hv_e with h | h <;> rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd (h.symm.trans h1) (by simp)
          · exact absurd (h.symm.trans h1) (by simp)
          · exact absurd (h.symm.trans h2) (by simp)
          · exact absurd (h.symm.trans h2) (by simp)
      rcases hv_e with h | h
      · rw [h] at hadj
        have h1 : e.1.1 = .inr (v, 0) ∨ e.1.1 = .inr (v, 1) := by
          rw [h]; rcases k with ⟨kv, hkv⟩; interval_cases kv <;> [left; right] <;> rfl
        cases hy : e.1.2 with
        | inl u =>
          rw [hy] at hadj; dsimp [earGraph] at hadj; subst hadj
          exact ⟨Or.inr h1, Or.inl rfl⟩
        | inr q =>
          rw [hy] at hadj; dsimp [earGraph] at hadj; rcases q with ⟨u, l⟩
          rcases hadj with ⟨rfl, _⟩
          have h2 : (l = 0 ∨ l = 1) := by rcases l with ⟨lv, hlv⟩; interval_cases lv <;> [left; right] <;> rfl
          exact ⟨Or.inr h1, Or.inr (by rcases h2 with rfl | rfl <;> [left; right] <;> rfl)⟩
      · rw [h] at hadj
        have h2 : e.1.2 = .inr (v, 0) ∨ e.1.2 = .inr (v, 1) := by
          rw [h]; rcases k with ⟨kv, hkv⟩; interval_cases kv <;> [left; right] <;> rfl
        cases hx : e.1.1 with
        | inl u =>
          rw [hx] at hadj; dsimp [earGraph] at hadj; subst hadj
          exact ⟨Or.inl rfl, Or.inr h2⟩
        | inr q =>
          rw [hx] at hadj; dsimp [earGraph] at hadj; rcases q with ⟨u, l⟩
          rcases hadj with ⟨rfl, _⟩
          have h1 : (l = 0 ∨ l = 1) := by rcases l with ⟨lv, hlv⟩; interval_cases lv <;> [left; right] <;> rfl
          exact ⟨Or.inr (by rcases h1 with rfl | rfl <;> [left; right] <;> rfl), Or.inr h2⟩
    have hp_ball : Real.sqrt (distSq (fG v) p) < rEar :=
      hear_seg_in_ball v e.1.1 e.1.2 he_in_v.1 he_in_v.2 p hp_e
    -- Now examine `e'`: either `e'` is an ear edge of some `w ≠ v`, OR `e'` is an `inl`-`inl` edge!
    cases hx' : e'.1.1 with
    | inr q1 =>
      -- `e'` is an ear edge of `w := q1.1`! Could `w = v`?
      rcases q1 with ⟨w, k1⟩
      have he'_in_w : (e'.1.1 = .inl w ∨ e'.1.1 = .inr (w, 0) ∨ e'.1.1 = .inr (w, 1)) ∧
                     (e'.1.2 = .inl w ∨ e'.1.2 = .inr (w, 0) ∨ e'.1.2 = .inr (w, 1)) := by
        have hadj' : (earGraph G).Adj e'.1.1 e'.1.2 := by
          rcases e'.2.1 with h | ⟨hpair, _⟩
          · exact h
          · exfalso; dsimp only [Sym2.ToRel] at hpair; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd (hx'.symm.trans h1) (by simp)
        rw [hx'] at hadj'
        have h1 : e'.1.1 = .inr (w, 0) ∨ e'.1.1 = .inr (w, 1) := by
          rw [hx']; rcases k1 with ⟨kv, hkv⟩; interval_cases kv <;> [left; right] <;> rfl
        cases hy' : e'.1.2 with
        | inl u => rw [hy'] at hadj'; dsimp [earGraph] at hadj'; subst hadj'; exact ⟨Or.inr h1, Or.inl rfl⟩
        | inr q2 =>
          rw [hy'] at hadj'; dsimp [earGraph] at hadj'; rcases q2 with ⟨u, l⟩; rcases hadj' with ⟨rfl, _⟩
          have h2 : l = 0 ∨ l = 1 := by rcases l with ⟨lv, hlv⟩; interval_cases lv <;> [left; right] <;> rfl
          exact ⟨Or.inr h1, Or.inr (by rcases h2 with rfl | rfl <;> [left; right] <;> rfl)⟩
      by_cases hwv : w = v
      · -- Two disjoint edges inside a 3-vertex triangle `{inl v, inr (v,0), inr (v,1)}` is IMPOSSIBLE!
        subst hwv
        rcases he_in_v.1 with h1 | h1 | h1 <;> rcases he_in_v.2 with h2 | h2 | h2 <;>
        rcases he'_in_w.1 with h3 | h3 | h3 <;> rcases he'_in_w.2 with h4 | h4 | h4 <;>
        first
          | exact Gplus.ne_of_adj e.2.1 (h1.trans h2.symm)
          | exact Gplus.ne_of_adj e'.2.1 (h3.trans h4.symm)
          | exact hdisj.1 (h1.trans h3.symm)
          | exact hdisj.2.1 (h1.trans h4.symm)
          | exact hdisj.2.2.1 (h2.trans h3.symm)
          | exact hdisj.2.2.2 (h2.trans h4.symm)
      · have hp_w : Real.sqrt (distSq (fG w) p) < rEar :=
          hear_seg_in_ball w e'.1.1 e'.1.2 he'_in_w.1 he'_in_w.2 p hp_e'
        have hgt := hrEar_vv v w (Ne.symm hwv)
        have htri := sqrt_distSq_triangle (fG v) p (fG w)
        rw [show distSq p (fG w) = distSq (fG w) p by unfold distSq; ring] at htri
        linarith
    | inl u1 =>
      cases hy' : e'.1.2 with
      | inr q2 =>
        rcases q2 with ⟨w, k2⟩
        have hadj' : (earGraph G).Adj (.inl u1) (.inr (w, k2)) := by
          rcases e'.2.1 with h | ⟨hpair, _⟩
          · rwa [hx', hy'] at h
          · exfalso; dsimp only [Sym2.ToRel] at hpair; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
            rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact absurd (hy'.symm.trans h2) (by simp)
        dsimp [earGraph] at hadj'; subst hadj'
        by_cases hu1v : u1 = v
        · subst hu1v
          have h3 : e'.1.1 = .inl u1 := hx'
          have h4 : e'.1.2 = .inr (u1, 0) ∨ e'.1.2 = .inr (u1, 1) := by
            rw [hy']; rcases k2 with ⟨kv, hkv⟩; interval_cases kv <;> [left; right] <;> rfl
          rcases he_in_v.1 with h1 | h1 | h1 <;> rcases he_in_v.2 with h2 | h2 | h2 <;>
          rcases h4 with h4 | h4 <;>
          first
            | exact Gplus.ne_of_adj e.2.1 (h1.trans h2.symm)
            | exact hdisj.1 (h1.trans h3.symm)
            | exact hdisj.2.1 (h1.trans h4.symm)
            | exact hdisj.2.2.1 (h2.trans h3.symm)
            | exact hdisj.2.2.2 (h2.trans h4.symm)
        · have he'_in_u1 : (e'.1.1 = .inl u1 ∨ e'.1.1 = .inr (u1, 0) ∨ e'.1.1 = .inr (u1, 1)) ∧
              (e'.1.2 = .inl u1 ∨ e'.1.2 = .inr (u1, 0) ∨ e'.1.2 = .inr (u1, 1)) := by
            refine ⟨Or.inl hx', Or.inr ?_⟩
            rw [hy']; rcases k2 with ⟨kv, hkv⟩; interval_cases kv <;> [left; right] <;> rfl
          have hp_w : Real.sqrt (distSq (fG u1) p) < rEar :=
            hear_seg_in_ball u1 e'.1.1 e'.1.2 he'_in_u1.1 he'_in_u1.2 p hp_e'
          have hgt := hrEar_vv v u1 (Ne.symm hu1v)
          have htri := sqrt_distSq_triangle (fG v) p (fG u1)
          rw [show distSq p (fG u1) = distSq (fG u1) p by unfold distSq; ring] at htri
          linarith
      | inl u2 =>
        -- `e' = (.inl u1, .inl u2)`: `u1 ≠ u2`!
        have hu12 : u1 ≠ u2 := fun h => Gplus.ne_of_adj e'.2.1 (hx'.trans ((congrArg Sum.inl h).trans hy'.symm))
        have hp_e'G : p ∈ ClosedSeg (fG u1) (fG u2) := by
          rw [hx', hy'] at hp_e'
          change p ∈ ClosedSeg (fAll (.inl u1)) (fAll (.inl u2)) at hp_e'
          rwa [hfAll_inl, hfAll_inl] at hp_e'
        by_cases hv1 : v = u1
        · -- `e'` leaves `fG v` along `gDir v u2`, while `e` must be `(.inr (v, 0), .inr (v, 1))` (since `e` is disjoint from `e'`!)!
          subst hv1
          have he_01 : (e.1.1 = .inr (v, 0) ∨ e.1.1 = .inr (v, 1)) ∧ (e.1.2 = .inr (v, 0) ∨ e.1.2 = .inr (v, 1)) := by
            refine ⟨he_in_v.1.resolve_left (fun h => hdisj.1 (h.trans hx'.symm)),
                    he_in_v.2.resolve_left (fun h => hdisj.2.2.1 (h.trans hx'.symm))⟩
          rcases hp_e with ⟨te, hte0, hte1, hpe_eq⟩
          have hp_cap : distSq (earCenter (v, 0)) p ≤ rEarSub ^ 2 := by
            have hpt_sub : ∀ z, (z = .inr (v, 0) ∨ z = .inr (v, 1)) →
                Real.sqrt (distSq (earCenter (v, 0)) (D.pos z)) < rEarSub := by
              rintro z (rfl | rfl)
              · rw [← Real.sqrt_sq hrEarSub_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) (hfAll_ear (v, 0))
              · rw [← Real.sqrt_sq hrEarSub_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) (hfAll_ear (v, 1))
            have h1 := hseg_shift (D.pos e.1.1) (D.pos e.1.2) (earCenter (v, 0)) (earCenter (v, 0)) te rEarSub
              hte0 hte1 (hpt_sub _ he_01.1) (hpt_sub _ he_01.2)
            have hcc : segPoint (earCenter (v, 0)) (earCenter (v, 0)) te = earCenter (v, 0) := by unfold segPoint; ext <;> (dsimp only; ring)
            rw [hcc, ← hpe_eq] at h1
            have := sq_le_sq' (by linarith [Real.sqrt_nonneg (distSq (earCenter (v, 0)) p)]) h1.le
            rwa [Real.sq_sqrt (distSq_nonneg _ _)] at this
          rcases hp_e'G with ⟨tp, htp0, htp1, htp_eq⟩
          let L := Real.sqrt (distSq (fG v) (fG u2))
          have hL_pos : 0 < L := Real.sqrt_pos.2 (distSq_pos_of_ne (fun h => hu12 (hfG_gp.inj h)))
          have hp_ray : p = ((fG v).1 + (tp * L) * (gDir v u2).1 + 0,
                             (fG v).2 + (tp * L) * (gDir v u2).2 + 0) := by
            have hL_ne : Real.sqrt (distSq (fG v) (fG u2)) ≠ 0 := hL_pos.ne'
            rw [htp_eq]; unfold segPoint gDir; dsimp only [L]; ext <;> (dsimp only; field_simp [hL_ne]; ring)
          exact half_cone_sep (Δ := (0, 0)) hrEar_pos hηE_pos hηE_le (huEar_unit v) (hgDir_unit v u2 hu12)
            (hηE_dot v u2 hu12.symm) hrEarSub_pos.le (min_le_left _ _) (min_le_right _ _)
            le_rfl (by positivity) (by positivity) (mul_nonneg htp0 hL_pos.le)
            (by unfold distSq; dsimp only; norm_num) hp_cap hp_ray.symm
        · by_cases hv2 : v = u2
          · subst hv2
            have he_01 : (e.1.1 = .inr (v, 0) ∨ e.1.1 = .inr (v, 1)) ∧ (e.1.2 = .inr (v, 0) ∨ e.1.2 = .inr (v, 1)) := by
              refine ⟨he_in_v.1.resolve_left (fun h => hdisj.2.1 (h.trans hy'.symm)),
                      he_in_v.2.resolve_left (fun h => hdisj.2.2.2 (h.trans hy'.symm))⟩
            rcases hp_e with ⟨te, hte0, hte1, hpe_eq⟩
            have hp_cap : distSq (earCenter (v, 0)) p ≤ rEarSub ^ 2 := by
              have hpt_sub : ∀ z, (z = .inr (v, 0) ∨ z = .inr (v, 1)) →
                  Real.sqrt (distSq (earCenter (v, 0)) (D.pos z)) < rEarSub := by
                rintro z (rfl | rfl)
                · rw [← Real.sqrt_sq hrEarSub_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) (hfAll_ear (v, 0))
                · rw [← Real.sqrt_sq hrEarSub_pos.le]; exact Real.sqrt_lt_sqrt (distSq_nonneg _ _) (hfAll_ear (v, 1))
              have h1 := hseg_shift (D.pos e.1.1) (D.pos e.1.2) (earCenter (v, 0)) (earCenter (v, 0)) te rEarSub
                hte0 hte1 (hpt_sub _ he_01.1) (hpt_sub _ he_01.2)
              have hcc : segPoint (earCenter (v, 0)) (earCenter (v, 0)) te = earCenter (v, 0) := by unfold segPoint; ext <;> (dsimp only; ring)
              rw [hcc, ← hpe_eq] at h1
              have := sq_le_sq' (by linarith [Real.sqrt_nonneg (distSq (earCenter (v, 0)) p)]) h1.le
              rwa [Real.sq_sqrt (distSq_nonneg _ _)] at this
            rcases ClosedSeg_symm hp_e'G with ⟨tp, htp0, htp1, htp_eq⟩
            let L := Real.sqrt (distSq (fG v) (fG u1))
            have hL_pos : 0 < L := Real.sqrt_pos.2 (distSq_pos_of_ne (fun h => hu12.symm (hfG_gp.inj h)))
            have hp_ray : p = ((fG v).1 + (tp * L) * (gDir v u1).1 + 0,
                               (fG v).2 + (tp * L) * (gDir v u1).2 + 0) := by
              have hL_ne : Real.sqrt (distSq (fG v) (fG u1)) ≠ 0 := hL_pos.ne'
              rw [htp_eq]; unfold segPoint gDir; dsimp only [L]; ext <;> (dsimp only; field_simp [hL_ne]; ring)
            exact half_cone_sep (Δ := (0, 0)) hrEar_pos hηE_pos hηE_le (huEar_unit v) (hgDir_unit v u1 hu12.symm)
              (hηE_dot v u1 hu12) hrEarSub_pos.le (min_le_left _ _) (min_le_right _ _)
              le_rfl (by positivity) (by positivity) (mul_nonneg htp0 hL_pos.le)
              (by unfold distSq; dsimp only; norm_num) hp_cap hp_ray.symm
          · -- `v ∉ {u1, u2}`: `dist(fG v, p) > 4 * rEar > rEar`!
            have hgt := hrEar_ve u1 u2 v hu12 hv1 hv2 p hp_e'G
            linarith
  -- Step 7: Verify veto edge `(.inl a, .inl b)` is 100% UNCROSSED in `D`!
  have hveto_unc : ∀ e : DirEdge Gplus,
      ({e.1.1, e.1.2} : Finset (EarVert V)) = {.inl a, .inl b} →
      (edgeCrossings D e).card = 0 := by
    intro e he_ab
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have hm : c.1.1 = e ∨ c.1.2 = e := (Finset.mem_filter.1 hc).2
    have hex_other : ∃ e' : DirEdge Gplus, DisjDirEdges e e' ∧
        c ∈ edgeCrossings D e' ∧
        ¬ Disjoint (ClosedSeg (D.pos e.1.1) (D.pos e.1.2)) (ClosedSeg (D.pos e'.1.1) (D.pos e'.1.2)) := by
      rcases hm with h1 | h2
      · exact ⟨c.1.2, h1 ▸ c.2.2.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩, h1 ▸ c.2.2.2⟩
      · have hd := c.2.2.1
        exact ⟨c.1.1, h2 ▸ ⟨hd.1.symm, hd.2.2.1.symm, hd.2.1.symm, hd.2.2.2.symm⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩,
          fun h => c.2.2.2 (h2 ▸ h.symm)⟩
    obtain ⟨e', hdisj, hce', hnd⟩ := hex_other
    -- `e'` cannot contain an ear vertex (by `hear_edge_uncrossed`)!
    cases hx' : e'.1.1 with
    | inr q =>
      have h0 := hear_edge_uncrossed e' ⟨q.1, q.2, Or.inl hx'⟩
      have hpos := Finset.card_pos.2 ⟨c, hce'⟩; omega
    | inl x =>
      cases hy' : e'.1.2 with
      | inr q =>
        have h0 := hear_edge_uncrossed e' ⟨q.1, q.2, Or.inr hy'⟩
        have hpos := Finset.card_pos.2 ⟨c, hce'⟩; omega
      | inl y =>
        -- Both `e` and `e'` are `inl`-`inl` edges, and `e` is `{a, b}`, so `e'` is a `G`-edge disjoint from `{a, b}`!
        have he_pair : (e.1.1 = .inl a ∧ e.1.2 = .inl b) ∨ (e.1.1 = .inl b ∧ e.1.2 = .inl a) := by
          have h1 : e.1.1 ∈ ({.inl a, .inl b} : Finset (EarVert V)) := by rw [← he_ab]; simp
          have h2 : e.1.2 ∈ ({.inl a, .inl b} : Finset (EarVert V)) := by rw [← he_ab]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1)
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1)
        have hxy_ne : x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
          rcases he_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨fun h => hdisj.1 (h1.trans ((congrArg Sum.inl h.symm).trans hx'.symm)),
                   fun h => hdisj.2.2.1 (h2.trans ((congrArg Sum.inl h.symm).trans hx'.symm)),
                   fun h => hdisj.2.1 (h1.trans ((congrArg Sum.inl h.symm).trans hy'.symm)),
                   fun h => hdisj.2.2.2 (h2.trans ((congrArg Sum.inl h.symm).trans hy'.symm))⟩
          · exact ⟨fun h => hdisj.2.2.1 (h2.trans ((congrArg Sum.inl h.symm).trans hx'.symm)),
                   fun h => hdisj.1 (h1.trans ((congrArg Sum.inl h.symm).trans hx'.symm)),
                   fun h => hdisj.2.2.2 (h2.trans ((congrArg Sum.inl h.symm).trans hy'.symm)),
                   fun h => hdisj.2.1 (h1.trans ((congrArg Sum.inl h.symm).trans hy'.symm))⟩
        have hGxy : G.Adj x y := by
          rcases e'.2.1 with h | ⟨hpair, _⟩
          · rwa [hx', hy'] at h
          · exfalso; dsimp only [Sym2.ToRel] at hpair; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
            rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxy_ne.1 (Sum.inl.inj (hx'.symm.trans h1))
            · exact hxy_ne.2.1 (Sum.inl.inj (hx'.symm.trans h1))
        have hdisjG := hab_uncrossed_G x y hGxy hxy_ne.1 hxy_ne.2.1 hxy_ne.2.2.1 hxy_ne.2.2.2
        apply hnd
        rw [hx', hy']; change Disjoint (ClosedSeg (fAll e.1.1) (fAll e.1.2)) (ClosedSeg (fAll (.inl x)) (fAll (.inl y)))
        rw [hfAll_inl, hfAll_inl]
        rcases he_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hfAll_inl, hfAll_inl]; exact hdisjG
        · rw [h1, h2, hfAll_inl, hfAll_inl]
          have hsym : ClosedSeg (fG b) (fG a) = ClosedSeg (fG a) (fG b) := Set.ext fun _ => ⟨ClosedSeg_symm, ClosedSeg_symm⟩
          rw [hsym]; exact hdisjG
  -- Step 8: Count total crossings `Fintype.card (Crossing D) ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM`!
  have hcross_bound : Fintype.card (Crossing D) ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM := by
    -- Every crossing `c : Crossing D` involves TWO `inl`-`inl` `G`-edges whose macro-segments share a vertex `u : VM`!
    have hc_share : ∀ c : Crossing D, ∃ (u : VM) (x1 y1 x2 y2 : V),
        c.1.1.1 = (.inl x1, .inl y1) ∧ c.1.2.1 = (.inl x2, .inl y2) ∧
        (host x1 = u ∨ host y1 = u) ∧ (host x2 = u ∨ host y2 = u) ∧
        (host x1 = host y1 ∨ M.Adj (host x1) (host y1)) ∧
        (host x2 = host y2 ∨ M.Adj (host x2) (host y2)) := by
      intro c
      have hce1 : c ∈ edgeCrossings D c.1.1 := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
      have hce2 : c ∈ edgeCrossings D c.1.2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩
      have hinl : ∀ e : DirEdge Gplus, c ∈ edgeCrossings D e →
          ∃ x y : V, e.1 = (.inl x, .inl y) ∧ (host x = host y ∨ M.Adj (host x) (host y)) := by
        intro e hce
        cases hx : e.1.1 with
        | inr q => exfalso; have := hear_edge_uncrossed e ⟨q.1, q.2, Or.inl hx⟩; have := Finset.card_pos.2 ⟨c, hce⟩; omega
        | inl x =>
          cases hy : e.1.2 with
          | inr q => exfalso; have := hear_edge_uncrossed e ⟨q.1, q.2, Or.inr hy⟩; have := Finset.card_pos.2 ⟨c, hce⟩; omega
          | inl y =>
            refine ⟨x, y, Prod.ext hx hy, ?_⟩
            rcases e.2.1 with h | ⟨hpair, _⟩
            · exact hlocal x y (by rwa [hx, hy] at h)
            · left; dsimp only [Sym2.ToRel] at hpair; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hpair
              rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [Sum.inl.inj (hx.symm.trans h1), Sum.inl.inj (hy.symm.trans h2)]; exact hhost_ab
              · rw [Sum.inl.inj (hx.symm.trans h1), Sum.inl.inj (hy.symm.trans h2)]; exact hhost_ab.symm
      obtain ⟨x1, y1, he1, hloc1⟩ := hinl c.1.1 hce1
      obtain ⟨x2, y2, he2, hloc2⟩ := hinl c.1.2 hce2
      -- Macro-segments MUST share a vertex `u : VM` (else `hεM_sep` contradicts crossing!)!
      have hnot_disj : ¬ (host x1 ≠ host x2 ∧ host x1 ≠ host y2 ∧ host y1 ≠ host x2 ∧ host y1 ≠ host y2) := by
        rintro ⟨d1, d2, d3, d4⟩
        have hnd := c.2.2.2; rw [Set.not_disjoint_iff] at hnd
        obtain ⟨p, hp1, hp2⟩ := hnd
        have h1 : p ∈ ClosedSeg (fG x1) (fG y1) := by
          have : c.1.1.1.1 = .inl x1 := congrArg Prod.fst he1
          have : c.1.1.1.2 = .inl y1 := congrArg Prod.snd he1
          rw [‹c.1.1.1.1 = .inl x1›, ‹c.1.1.1.2 = .inl y1›] at hp1
          change p ∈ ClosedSeg (fAll (.inl x1)) (fAll (.inl y1)) at hp1; rwa [hfAll_inl, hfAll_inl] at hp1
        have h2 : p ∈ ClosedSeg (fG x2) (fG y2) := by
          have : c.1.2.1.1 = .inl x2 := congrArg Prod.fst he2
          have : c.1.2.1.2 = .inl y2 := congrArg Prod.snd he2
          rw [‹c.1.2.1.1 = .inl x2›, ‹c.1.2.1.2 = .inl y2›] at hp2
          change p ∈ ClosedSeg (fAll (.inl x2)) (fAll (.inl y2)) at hp2; rwa [hfAll_inl, hfAll_inl] at hp2
        rcases h1 with ⟨t1, ht10, ht11, hp1e⟩; rcases h2 with ⟨t2, ht20, ht21, hp2e⟩
        have hsep := hεM_sep (host x1) (host y1) (host x2) (host y2) hloc1 hloc2 d1 d2 d3 d4
          (segPoint (posM (host x1)) (posM (host y1)) t1) ⟨t1, ht10, ht11, rfl⟩
          (segPoint (posM (host x2)) (posM (host y2)) t2) ⟨t2, ht20, ht21, rfl⟩
        have hs1 := hseg_shift (fG x1) (fG y1) (posM (host x1)) (posM (host y1)) t1 εM ht10 ht11 (hfG_in_ball x1) (hfG_in_ball y1)
        have hs2 := hseg_shift (fG x2) (fG y2) (posM (host x2)) (posM (host y2)) t2 εM ht20 ht21 (hfG_in_ball x2) (hfG_in_ball y2)
        rw [← hp1e] at hs1; rw [← hp2e] at hs2
        have htri := sqrt_distSq_triangle (segPoint (posM (host x1)) (posM (host y1)) t1) p
          (segPoint (posM (host x2)) (posM (host y2)) t2)
        rw [show distSq p (segPoint (posM (host x2)) (posM (host y2)) t2) =
            distSq (segPoint (posM (host x2)) (posM (host y2)) t2) p by unfold distSq; ring] at htri
        linarith
      push Not at hnot_disj
      by_cases h1 : host x1 = host x2
      · exact ⟨host x1, x1, y1, x2, y2, he1, he2, Or.inl rfl, Or.inl h1.symm, hloc1, hloc2⟩
      · by_cases h2 : host x1 = host y2
        · exact ⟨host x1, x1, y1, x2, y2, he1, he2, Or.inl rfl, Or.inr h2.symm, hloc1, hloc2⟩
        · by_cases h3 : host y1 = host x2
          · exact ⟨host y1, x1, y1, x2, y2, he1, he2, Or.inr rfl, Or.inl h3.symm, hloc1, hloc2⟩
          · exact ⟨host y1, x1, y1, x2, y2, he1, he2, Or.inr rfl, Or.inr (hnot_disj h1 h2 h3).symm, hloc1, hloc2⟩
    -- Count pairs of local pairs `(x, y)` touching `u : VM`!
    let localVerts (u : VM) : Finset V :=
      Finset.univ.filter fun x : V => host x = u ∨ M.Adj u (host x)
    have hlocalVerts_card : ∀ u : VM, (localVerts u).card ≤ (D_M + 1) * K := by
      intro u
      have hsub : localVerts u ⊆ (insert u (M.neighborFinset u)).biUnion (fun w => Finset.univ.filter fun x : V => host x = w) := by
        intro x hx
        rcases (Finset.mem_filter.1 hx).2 with h | h
        · exact Finset.mem_biUnion.2 ⟨u, Finset.mem_insert_self _ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
        · exact Finset.mem_biUnion.2 ⟨host x, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 h),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      calc (localVerts u).card
          ≤ ∑ w ∈ insert u (M.neighborFinset u), (Finset.univ.filter fun x : V => host x = w).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ insert u (M.neighborFinset u), K := Finset.sum_le_sum fun w _ => hfiber w
        _ = (insert u (M.neighborFinset u)).card * K := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (D_M + 1) * K := by
            apply Nat.mul_le_mul_right
            calc (insert u (M.neighborFinset u)).card ≤ (M.neighborFinset u).card + 1 := Finset.card_insert_le _ _
              _ = M.degree u + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
              _ ≤ D_M + 1 := by have := hMdeg u; omega
    let touchPairs (u : VM) : Finset (V × V) :=
      ((Finset.univ.filter fun x : V => host x = u) ×ˢ localVerts u) ∪
      (localVerts u ×ˢ (Finset.univ.filter fun x : V => host x = u))
    -- Wait: to keep `((D_M + 1) * K ^ 2) ^ 2` exact (without an extra factor of 4!), notice every
    -- crossing edge `e = (.inl x, .inl y)` is uniquely determined by its UNORDERED pair, or simply
    -- charge `(x, y)` to `u`: actually `(localVerts u ×ˢ (filter (host = u)))` has size `≤ (D_M+1)*K^2`
    -- and the union has size `≤ 2 * (D_M + 1) * K ^ 2`, wait — if we instead map `(x, y)` with `host x = u ∨ host y = u`
    -- to `if host x = u then (x, y) else (y, x)` (NO, that could lose the orientation!).
    -- Even better: `c` is an ordered pair `(e1, e2)` where `e1 = (.inl x1, .inl y1)` (`rank x1 < rank y1`)!
    -- Knowing the unordered set `{x1, y1}` UNIQUELY determines `e1` because `rank x1 < rank y1`!!
    -- So map `c ↦ (u, (x1', y1'), (x2', y2'))` where `x_i' ∈ fiber u` and `y_i' ∈ localVerts u` (putting the `u`-endpoint FIRST!!)!
    -- That map IS INJECTIVE on `Crossing D` because `{x_i', y_i'} = {x_i, y_i}` uniquely recovers `(x_i, y_i)` (since `rank x_i < rank y_i`)!!
    -- AND its codomain at each `u : VM` has cardinality `≤ (K * ((D_M + 1) * K)) ^ 2 = ((D_M + 1) * K ^ 2) ^ 2`!!
    let box (u : VM) : Finset ((V × V) × (V × V)) :=
      ((Finset.univ.filter fun x : V => host x = u) ×ˢ localVerts u) ×ˢ
      ((Finset.univ.filter fun x : V => host x = u) ×ˢ localVerts u)
    let target : Finset (Σ u : VM, (V × V) × (V × V)) := Finset.univ.sigma box
    have htarget_card : target.card ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM := by
      dsimp only [target]
      rw [Finset.card_sigma]
      calc ∑ u : VM, (box u).card
          ≤ ∑ _u : VM, ((D_M + 1) * K ^ 2) ^ 2 := Finset.sum_le_sum fun u _ => by
            dsimp only [box]
            rw [Finset.card_product, Finset.card_product]
            have h1 := hfiber u; have h2 := hlocalVerts_card u
            have h3 : (Finset.univ.filter fun x : V => host x = u).card * (localVerts u).card ≤ (D_M + 1) * K ^ 2 := by
              calc _ ≤ K * ((D_M + 1) * K) := Nat.mul_le_mul h1 h2
                _ = (D_M + 1) * K ^ 2 := by ring
            have h4 := Nat.mul_le_mul h3 h3
            simpa [sq] using h4
        _ = Fintype.card VM * ((D_M + 1) * K ^ 2) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM := by ring
    let enc : Crossing D → Σ u : VM, (V × V) × (V × V) := fun c =>
      let u := Classical.choose (hc_share c)
      let x1 := Classical.choose (Classical.choose_spec (hc_share c))
      let y1 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hc_share c)))
      let x2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_share c))))
      let y2 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_share c)))))
      ⟨u, (if host x1 = u then (x1, y1) else (y1, x1)), (if host x2 = u then (x2, y2) else (y2, x2))⟩
    have henc_mem : ∀ c : Crossing D, enc c ∈ target := by
      intro c
      have hmem_loc : ∀ {u' a' b' : VM}, a' = u' → (a' = b' ∨ M.Adj a' b') → (b' = u' ∨ M.Adj u' b') := by
        intro u' a' b' ha h; subst ha; rcases h with rfl | h; exact Or.inl rfl; exact Or.inr h
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_share c)))))
      rcases hsp with ⟨_, _, h1u, h2u, hloc1, hloc2⟩
      refine Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨?_, ?_⟩⟩
      · refine Finset.mem_product.2 ?_
        dsimp only [enc]; split_ifs with hx1
        · exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem_loc hx1 hloc1⟩⟩
        · have hy1 := h1u.resolve_left hx1
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hy1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem_loc hy1 (hloc1.imp Eq.symm (M.symm.symm _ _))⟩⟩
      · refine Finset.mem_product.2 ?_
        dsimp only [enc]; split_ifs with hx2
        · exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem_loc hx2 hloc2⟩⟩
        · have hy2 := h2u.resolve_left hx2
          exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hy2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem_loc hy2 (hloc2.imp Eq.symm (M.symm.symm _ _))⟩⟩
    have henc_inj : Function.Injective enc := by
      intro c1 c2 hEq
      have hsp1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_share c1)))))
      have hsp2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_share c2)))))
      have hpairs : (enc c1).2 = (enc c2).2 := eq_of_heq (Sigma.mk.inj_iff.1 hEq).2
      have hrec : ∀ {e1 e2 : DirEdge Gplus} {a1 b1 a2 b2 : V} {p1 p2 : Prop} [Decidable p1] [Decidable p2],
          e1.1 = (.inl a1, .inl b1) → e2.1 = (.inl a2, .inl b2) →
          (if p1 then (a1, b1) else (b1, a1)) = (if p2 then (a2, b2) else (b2, a2)) → e1 = e2 := by
        intro e1 e2 a1 b1 a2 b2 p1 p2 _ _ he1 he2 hif
        have hlt1 := e1.2.2; have hlt2 := e2.2.2
        rw [he1] at hlt1; rw [he2] at hlt2; dsimp only at hlt1 hlt2
        split_ifs at hif
        · rcases Prod.mk.inj hif with ⟨rfl, rfl⟩; exact Subtype.ext (he1.trans he2.symm)
        · rcases Prod.mk.inj hif with ⟨rfl, rfl⟩; omega
        · rcases Prod.mk.inj hif with ⟨rfl, rfl⟩; omega
        · rcases Prod.mk.inj hif with ⟨rfl, rfl⟩; exact Subtype.ext (he1.trans he2.symm)
      have he1_eq := hrec hsp1.1 hsp2.1 (congrArg Prod.fst hpairs)
      have he2_eq := hrec hsp1.2.1 hsp2.2.1 (congrArg Prod.snd hpairs)
      exact Subtype.ext (Prod.ext he1_eq he2_eq)
    calc Fintype.card (Crossing D)
        = (Finset.univ.image enc).card := by rw [Finset.card_image_of_injective _ henc_inj, Finset.card_univ]
      _ ≤ target.card := Finset.card_le_card fun z hz => by
          rcases Finset.mem_image.1 hz with ⟨c, _, rfl⟩; exact henc_mem c
      _ ≤ ((D_M + 1) * K ^ 2) ^ 2 * Fintype.card VM := htarget_card
  -- Step 9: Assemble all 3 properties (including uncrossed ear triangles for every `p : EarVert V`)!
  refine ⟨D, hcross_bound, hveto_unc, fun p => ?_⟩
  cases p with
  | inl v =>
    refine ⟨.inr (v, 0), .inr (v, 1), rfl, ⟨rfl, by decide⟩, rfl, fun e he => ?_⟩
    apply hear_edge_uncrossed e
    have hmem : ∀ x y : EarVert V, ({e.1.1, e.1.2} : Finset (EarVert V)) = {x, y} →
        (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) := by
      intro x y hpair
      have h1 : e.1.1 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
      have h2 : e.1.2 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1)
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1)
    rcases he with h | h | h
    · rcases hmem _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact ⟨v, 0, Or.inr h2⟩; exact ⟨v, 0, Or.inl h1⟩]
    · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 0, Or.inl h1⟩; exact ⟨v, 0, Or.inr h2⟩]
    · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 1, Or.inl h1⟩; exact ⟨v, 1, Or.inr h2⟩]
  | inr vk =>
    rcases vk with ⟨v, k⟩
    fin_cases k
    · refine ⟨.inr (v, 1), .inl v, ⟨rfl, by decide⟩, rfl, rfl, fun e he => ?_⟩
      apply hear_edge_uncrossed e
      have hmem : ∀ x y : EarVert V, ({e.1.1, e.1.2} : Finset (EarVert V)) = {x, y} →
          (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) := by
        intro x y hpair
        have h1 : e.1.1 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
        have h2 : e.1.2 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1) | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
      rcases he with h | h | h
      · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 0, Or.inl h1⟩; exact ⟨v, 0, Or.inr h2⟩]
      · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 1, Or.inl h1⟩; exact ⟨v, 1, Or.inr h2⟩]
      · rcases hmem _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact ⟨v, 0, Or.inr h2⟩; exact ⟨v, 0, Or.inl h1⟩]
    · refine ⟨.inl v, .inr (v, 0), rfl, rfl, ⟨rfl, by decide⟩, fun e he => ?_⟩
      apply hear_edge_uncrossed e
      have hmem : ∀ x y : EarVert V, ({e.1.1, e.1.2} : Finset (EarVert V)) = {x, y} →
          (e.1.1 = x ∧ e.1.2 = y) ∨ (e.1.1 = y ∧ e.1.2 = x) := by
        intro x y hpair
        have h1 : e.1.1 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
        have h2 : e.1.2 ∈ ({x, y} : Finset _) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first | exact absurd (h1.trans h2.symm) (Gplus.ne_of_adj e.2.1) | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
      rcases he with h | h | h
      · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 1, Or.inl h1⟩; exact ⟨v, 1, Or.inr h2⟩]
      · rcases hmem _ _ h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact ⟨v, 0, Or.inr h2⟩; exact ⟨v, 0, Or.inl h1⟩]
      · rcases hmem _ _ h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ⟨v, 0, Or.inl h1⟩; exact ⟨v, 0, Or.inr h2⟩]

end LocalEarDrawing

end LocalSectors

end FracDenom