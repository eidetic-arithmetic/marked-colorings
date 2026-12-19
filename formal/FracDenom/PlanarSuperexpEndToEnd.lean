/-
End-to-end unconditional proof of `Proposition~\ref{walsh-planar}` and `Theorem~\ref{planar-superexp}`
in Lean 4.36.0:

1. `walshMacroGraph_connected`: for every `k : ℕ`, `WalshPlanar.walshMacroGraph k` is connected.
2. `walshHostedSys`: for every `k ≥ 2` (`r = 2 ^ k ≥ 4`), an explicit `HostedSys (walshMacroGraph k)`
   compiling the structured `q = r^(r-1)` local-leaf Walsh trial system with `O(1)` (`258`) vertices
   per macro-node.
3. `walshLocal_sound`: every weight-`3` fractional coloring of `localGraph (walshHostedSys k hk)`
   forces `eventMass = 1 / r ^ (r - 1)` on the intra-node veto pair `(a, b)`.
4. `walshLocal_integral`: explicit scale-`r ^ (r - 1)` integral `3`-coloring of
   `localGraph (walshHostedSys k hk)` with `intEvent = 1` on `(a, b)`.
5. `walsh_planar_deg4_exact`: composing `localGraph_generalDrawing_with_ears` → `planarizeGraph` +
   `planarizeGraph_with_uncrossed_veto` → `spreadAll_isPlanar_deg4` produces, for every `k ≥ 2`,
   a straight-line planar degree-`4` graph `H` on `≤ C_walsh * 2 ^ k` vertices with `χ_f(H) = 3`,
   `IsPlanar (H ⊔ edge u v)`, `DegLE (H ⊔ edge u v) 4`, compulsory event mass `= 1 / r ^ (r - 1)`,
   and a scale-`r ^ (r - 1)` integral realization of event count `1`.
6. `planar_superexp_deg4_end_to_end`: for all sufficiently large `N`, an `N`-vertex straight-line
   planar graph of maximum degree `≤ 4` with `0 < χ_f - 3 ≤ exp(-N log N / (8 C))` and
   `N log N / (8 C) ≤ log q` for every denominator `q` of `χ_f`.
-/
import FracDenom.LocalSectors
import FracDenom.PlanarSuperexp

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace FracDenom

open Walsh WalshPlanar PlanarEmbed PlanarCrossover PlanarDeg4
  PlanarDeg4Embed PlanarCrossoverGeom PlanarCrossoverEmbed LocalSectors PlanarSuperexp

namespace PlanarSuperexpEndToEnd

noncomputable local instance {k : ℕ} : DecidableEq (WalshEmbNode k) := Classical.decEq _
local instance {VM W C E : Type} [DecidableEq VM] [DecidableEq W] [DecidableEq C] [DecidableEq E] :
    DecidableEq (LocalTab VM W C E) := fun a b => instDecidableEqSum a b
local instance {V : Type} [DecidableEq V] :
    DecidableEq (EarVert V) := fun a b => instDecidableEqSum a b
local instance {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} :
    DecidableEq (DirEdge G) := fun a b => Subtype.instDecidableEq a b
local instance {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : GeneralDrawing G) :
    DecidableEq (Crossing D) := fun a b => Subtype.instDecidableEq a b

private lemma mem_edgeCrossings_of_side {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (D : GeneralDrawing G) (c : Crossing D) (side : Fin 2) :
    c ∈ edgeCrossings D (if side = 0 then c.1.1 else c.1.2) := by
  rcases side with ⟨sv, hsv⟩; interval_cases sv
  · exact (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩ : c ∈ edgeCrossings D _)
  · exact (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩ : c ∈ edgeCrossings D _)

/-! ### Part 1: Connectedness of `walshMacroGraph k` and bit-reversed Walsh invariance -/

private lemma walshAdj_of_edge {k : ℕ} (e : WalshEdge k) :
    (walshMacroGraph k).Adj (edgeEnds e).1 (edgeEnds e).2 :=
  ⟨e, Or.inl rfl⟩

private lemma walshAdj_of_edge_symm {k : ℕ} (e : WalshEdge k) :
    (walshMacroGraph k).Adj (edgeEnds e).2 (edgeEnds e).1 :=
  ⟨e, Or.inr rfl⟩

private lemma upper_reachable_root (k : ℕ) :
    ∀ (d : Fin (k + 1)) (j : Fin (2 ^ d.val)),
      (walshMacroGraph k).Reachable (.upper ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩) (.upper d j) := by
  intro d
  rcases d with ⟨dv, hdv⟩
  induction dv with
  | zero =>
    intro j
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by have h0 : j.val < 2 ^ 0 := j.isLt; dsimp only; omega)
    subst hj; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro j
    have hm : m < k := by omega
    let p : Fin (2 ^ m) := ⟨j.val / 2, by
      have hj : j.val < 2 ^ m * 2 := Nat.lt_of_lt_of_eq j.isLt (pow_succ 2 m)
      omega⟩
    let b : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    have hstep := walshAdj_of_edge (.uTree ⟨m, hm⟩ p b)
    have hreach_p := ih (by omega) p
    have hend : (edgeEnds (WalshEdge.uTree (k := k) ⟨m, hm⟩ p b)).2 = .upper ⟨m + 1, hdv⟩ j := by
      dsimp [edgeEnds, p, b]
      congr 1
      apply Fin.ext; dsimp; omega
    have hstart : (edgeEnds (WalshEdge.uTree (k := k) ⟨m, hm⟩ p b)).1 = .upper ⟨m, by omega⟩ p := rfl
    rw [hstart, hend] at hstep
    exact hreach_p.trans hstep.reachable

private lemma lower_reachable_root (k : ℕ) :
    ∀ (d : Fin (k + 1)) (j : Fin (2 ^ d.val)),
      (walshMacroGraph k).Reachable (.lower ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩) (.lower d j) := by
  intro d
  rcases d with ⟨dv, hdv⟩
  induction dv with
  | zero =>
    intro j
    have hj : j = ⟨0, by simp⟩ := Fin.ext (by have h0 : j.val < 2 ^ 0 := j.isLt; dsimp only; omega)
    subst hj; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro j
    have hm : m < k := by omega
    let p : Fin (2 ^ m) := ⟨j.val / 2, by
      have hj : j.val < 2 ^ m * 2 := Nat.lt_of_lt_of_eq j.isLt (pow_succ 2 m)
      omega⟩
    let b : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    have hstep := walshAdj_of_edge (.lTree ⟨m, hm⟩ p b)
    have hreach_p := ih (by omega) p
    have hend : (edgeEnds (WalshEdge.lTree (k := k) ⟨m, hm⟩ p b)).2 = .lower ⟨m + 1, hdv⟩ j := by
      dsimp [edgeEnds, p, b]
      congr 1
      apply Fin.ext; dsimp; omega
    have hstart : (edgeEnds (WalshEdge.lTree (k := k) ⟨m, hm⟩ p b)).1 = .lower ⟨m, by omega⟩ p := rfl
    rw [hstart, hend] at hstep
    exact hreach_p.trans hstep.reachable

/-- `WalshPlanar.walshMacroGraph k` is connected for ALL `k : ℕ`! -/
theorem walshMacroGraph_connected (k : ℕ) : (walshMacroGraph k).Connected := by
  let r0 : WalshEmbNode k := .upper ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩
  have hlow_root : (walshMacroGraph k).Reachable r0 (.lower ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩) := by
    have h1 := upper_reachable_root k (Fin.last k) ⟨0, Nat.two_pow_pos k⟩
    have h2 : (walshMacroGraph k).Adj (.upper (Fin.last k) ⟨0, Nat.two_pow_pos k⟩)
        (.lower (Fin.last k) ⟨0, Nat.two_pow_pos k⟩) := walshAdj_of_edge (.leafVert ⟨0, Nat.two_pow_pos k⟩)
    have h3 := (lower_reachable_root k (Fin.last k) ⟨0, Nat.two_pow_pos k⟩).symm
    exact (h1.trans h2.reachable).trans h3
  have hall : ∀ u : WalshEmbNode k, (walshMacroGraph k).Reachable r0 u := by
    intro u
    cases u with
    | upper d j => exact upper_reachable_root k d j
    | lower d j => exact hlow_root.trans (lower_reachable_root k d j)
    | archUp d =>
      exact (upper_reachable_root k d.castSucc ⟨0, Nat.two_pow_pos _⟩).trans
        (walshAdj_of_edge_symm (.archTop d)).reachable
    | archLow d =>
      exact ((upper_reachable_root k d.castSucc ⟨0, Nat.two_pow_pos _⟩).trans
        (walshAdj_of_edge_symm (.archTop d)).reachable).trans
        (walshAdj_of_edge (.archVert d)).reachable
    | doub s =>
      rcases s with ⟨sv, hsv⟩
      induction sv with
      | zero =>
        exact (upper_reachable_root k (Fin.last k) ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩).trans
          (walshAdj_of_edge (.doubStart hsv)).reachable
      | succ m ih =>
        exact (ih (by omega)).trans (walshAdj_of_edge (.doubStep m hsv)).reachable
  have : Nonempty (WalshEmbNode k) := ⟨r0⟩
  exact ⟨fun u v => (hall u).symm.trans (hall v)⟩

/-- Bit-reversed address matching the MSB-first branching of `walshMacroGraph k`. -/
def revAddrOf {k : ℕ} (j : Fin (2 ^ k)) : Addr k :=
  fun b => addrOf j (Fin.rev b)

lemma revAddrOf_bit {k : ℕ} (j : Fin (2 ^ k)) (b : Fin k) :
    (revAddrOf j b).val = (j.val / 2 ^ (k - 1 - b.val)) % 2 := by
  unfold revAddrOf addrOf
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  simp [Fin.val_rev]
  have hsub : k - (b.val + 1) = k - 1 - b.val := by omega
  rw [hsub]

/-- Bit-reversal preserves the Walsh matrix: `W (revAddrOf i) (revAddrOf j) = W (addrOf i) (addrOf j)`. -/
lemma W_revAddrOf {k : ℕ} (i j : Fin (2 ^ k)) :
    W (revAddrOf i) (revAddrOf j) = W (addrOf i) (addrOf j) := by
  unfold W revAddrOf
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl

/-- Parity of `revAddrOf i · revAddrOf j` determines `W (addrOf i) (addrOf j)`. -/
lemma W_eq_of_parity {k : ℕ} (i j : Fin (2 ^ k)) :
    W (addrOf i) (addrOf j) =
      if (∑ b : Fin k, (revAddrOf i b * revAddrOf j b).val) % 2 = 1 then -1 else 1 := by
  rw [← W_revAddrOf]
  unfold W
  set s := ∑ b : Fin k, (revAddrOf i b * revAddrOf j b).val
  have hmod : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s
  rcases hmod with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte]
    exact Even.neg_one_pow (Nat.even_iff.2 h0)
  · simp only [h1, ↓reduceIte]
    exact Odd.neg_one_pow (Nat.odd_iff.2 h1)

/-! ### Part 2: `walshHostedSys` — uniform local `1`-in-`3` Walsh system on `walshMacroGraph k` -/

abbrev NW : ℕ := 27
abbrev NC : ℕ := 27
abbrev NE : ℕ := 2

abbrev WW (k : ℕ) := WalshEmbNode k × Fin NW
abbrev WC (k : ℕ) := WalshEmbNode k × Fin NC
abbrev WE (k : ℕ) := WalshEmbNode k × Fin NE

-- Named slot indices (just `Fin 27` constants for total clarity!)
private abbrev sCF : Fin NW := ⟨0, by decide⟩
-- Upper node slots
private abbrev sUInd : Fin NW := ⟨1, by decide⟩
private abbrev sUTX : Fin NW := ⟨2, by decide⟩
private abbrev sUTYp : Fin NW := ⟨3, by decide⟩
private abbrev sUTYn : Fin NW := ⟨4, by decide⟩
private abbrev sUIndL : Fin NW := ⟨5, by decide⟩
private abbrev sUIndR : Fin NW := ⟨6, by decide⟩
private abbrev sURsum : Fin NW := ⟨7, by decide⟩
private abbrev sURsumN : Fin NW := ⟨8, by decide⟩
private abbrev sRootTY : Fin NW := ⟨9, by decide⟩
private abbrev sMX0 : Fin NW := ⟨10, by decide⟩
private abbrev sMX1 : Fin NW := ⟨11, by decide⟩
private abbrev sMX2 : Fin NW := ⟨12, by decide⟩
private abbrev sMX3 : Fin NW := ⟨13, by decide⟩
private abbrev sMYp0 : Fin NW := ⟨14, by decide⟩
private abbrev sMYp1 : Fin NW := ⟨15, by decide⟩
private abbrev sMYp2 : Fin NW := ⟨16, by decide⟩
private abbrev sMYp3 : Fin NW := ⟨17, by decide⟩
private abbrev sMYn0 : Fin NW := ⟨18, by decide⟩
private abbrev sMYn1 : Fin NW := ⟨19, by decide⟩
private abbrev sMYn2 : Fin NW := ⟨20, by decide⟩
private abbrev sMYn3 : Fin NW := ⟨21, by decide⟩
private abbrev sUH0 : Fin NW := ⟨22, by decide⟩
private abbrev sUH0orTY : Fin NW := ⟨23, by decide⟩
-- Arch node slot
private abbrev sABit : Fin NW := ⟨1, by decide⟩
-- Lower node slots
private abbrev sLPar : Fin NW := ⟨1, by decide⟩
private abbrev sLBit : Fin NW := ⟨2, by decide⟩      -- internal lower (`d < k`)
private abbrev sLParXor : Fin NW := ⟨3, by decide⟩   -- internal lower (`d < k`)
private abbrev sMXor0 : Fin NW := ⟨4, by decide⟩
private abbrev sMXor1 : Fin NW := ⟨5, by decide⟩
private abbrev sMXor2 : Fin NW := ⟨6, by decide⟩
private abbrev sMXor3 : Fin NW := ⟨7, by decide⟩
-- Leaf lower (`d = k`) slots
private abbrev sLTX : Fin NW := ⟨2, by decide⟩
private abbrev sLTYp : Fin NW := ⟨3, by decide⟩
private abbrev sLTYn : Fin NW := ⟨4, by decide⟩
private abbrev sLX : Fin NW := ⟨5, by decide⟩
private abbrev sLYp : Fin NW := ⟨6, by decide⟩
private abbrev sLYn : Fin NW := ⟨7, by decide⟩
private abbrev sLH0 : Fin NW := ⟨8, by decide⟩
private abbrev sMPN0 : Fin NW := ⟨9, by decide⟩
private abbrev sMPN1 : Fin NW := ⟨10, by decide⟩     -- `P_i = lTX ∧ ¬lPar`
private abbrev sMPN2 : Fin NW := ⟨11, by decide⟩
private abbrev sMPN3 : Fin NW := ⟨12, by decide⟩     -- `N_i = lTX ∧ lPar`
private abbrev sMQTp0 : Fin NW := ⟨13, by decide⟩
private abbrev sMQTp1 : Fin NW := ⟨14, by decide⟩    -- `lTYp ∧ ¬lPar`
private abbrev sMQTp2 : Fin NW := ⟨15, by decide⟩
private abbrev sMQTp3 : Fin NW := ⟨16, by decide⟩    -- `lTYp ∧ lPar`
private abbrev sMQTn0 : Fin NW := ⟨17, by decide⟩
private abbrev sMQTn1 : Fin NW := ⟨18, by decide⟩    -- `lTYn ∧ ¬lPar`
private abbrev sMQTn2 : Fin NW := ⟨19, by decide⟩
private abbrev sMQTn3 : Fin NW := ⟨20, by decide⟩    -- `lTYn ∧ lPar`
private abbrev sLQ : Fin NW := ⟨21, by decide⟩       -- `Q_i = mQTp1 ⊔ mQTn3`
private abbrev sLT : Fin NW := ⟨22, by decide⟩       -- `T_i = mQTp3 ⊔ mQTn1`
private abbrev sLLeafLHS : Fin NW := ⟨23, by decide⟩ -- `lYp ⊔ N_i`
private abbrev sLLeafRHS : Fin NW := ⟨24, by decide⟩ -- `lYn ⊔ P_i`
private abbrev sLNextX : Fin NW := ⟨25, by decide⟩
private abbrev sLShiftLHS : Fin NW := ⟨26, by decide⟩
-- Doubling node slots
private abbrev sDIn : Fin NW := ⟨1, by decide⟩
private abbrev sDCopy : Fin NW := ⟨2, by decide⟩
private abbrev sDOut : Fin NW := ⟨3, by decide⟩

-- Clause constructors: `Fin 3 → WW k × Bool`
private def clConstF {k : ℕ} (u : WalshEmbNode k) : Fin 3 → WW k × Bool
  | ⟨0, _⟩ => ((u, sCF), true)
  | ⟨1, _⟩ => ((u, sCF), true)
  | ⟨2, _⟩ => ((u, sCF), false)

private def clConstT {k : ℕ} (w : WW k) : Fin 3 → WW k × Bool
  | ⟨0, _⟩ => (w, false)
  | ⟨1, _⟩ => (w, false)
  | ⟨2, _⟩ => (w, true)

/-- `x = y` using `constF u`: `[(x, T), (y, F), (cF u, T)]`. -/
private def clCopy {k : ℕ} (u : WalshEmbNode k) (x y : WW k) : Fin 3 → WW k × Bool
  | ⟨0, _⟩ => (x, true)
  | ⟨1, _⟩ => (y, false)
  | ⟨2, _⟩ => ((u, sCF), true)

/-- `z = x ⊔ y` (disjoint union): `[(x, T), (y, T), (z, F)]`. -/
private def clDisj {k : ℕ} (x y z : WW k) : Fin 3 → WW k × Bool
  | ⟨0, _⟩ => (x, true)
  | ⟨1, _⟩ => (y, true)
  | ⟨2, _⟩ => (z, false)

/-- The 4 minterm clauses for `(x, y)` → `(m0, m1, m2, m3)` = `(¬x∧¬y, x∧¬y, ¬x∧y, x∧y)`:
- `t = 0`: `x = m1 ⊔ m3` → `[(m1, T), (m3, T), (x, F)]`
- `t = 1`: `¬x = m0 ⊔ m2` → `[(m0, T), (m2, T), (x, T)]`
- `t = 2`: `y = m2 ⊔ m3` → `[(m2, T), (m3, T), (y, F)]`
- `t = 3`: `¬y = m0 ⊔ m1` → `[(m0, T), (m1, T), (y, T)]`. -/
private def clMinterm {k : ℕ} (x y m0 m1 m2 m3 : WW k) (t : Fin 4) : Fin 3 → WW k × Bool :=
  match t with
  | ⟨0, _⟩ => fun | ⟨0, _⟩ => (m1, true) | ⟨1, _⟩ => (m3, true) | ⟨2, _⟩ => (x, false)
  | ⟨1, _⟩ => fun | ⟨0, _⟩ => (m0, true) | ⟨1, _⟩ => (m2, true) | ⟨2, _⟩ => (x, true)
  | ⟨2, _⟩ => fun | ⟨0, _⟩ => (m2, true) | ⟨1, _⟩ => (m3, true) | ⟨2, _⟩ => (y, false)
  | ⟨3, _⟩ => fun | ⟨0, _⟩ => (m0, true) | ⟨1, _⟩ => (m1, true) | ⟨2, _⟩ => (y, true)

-- Helper parent/child node constructors
private def upperParent {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : 0 < d.val) : WalshEmbNode k :=
  .upper ⟨d.val - 1, by omega⟩ ⟨a.val / 2, by
    have ha := a.isLt
    have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
      conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    change a.val / 2 < 2 ^ (d.val - 1); omega⟩

private def lowerParent {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : 0 < d.val) : WalshEmbNode k :=
  .lower ⟨d.val - 1, by omega⟩ ⟨a.val / 2, by
    have ha := a.isLt
    have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
      conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    change a.val / 2 < 2 ^ (d.val - 1); omega⟩

private def upperChild {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : d.val < k) (b : Fin 2) :
    WalshEmbNode k :=
  .upper ⟨d.val + 1, by omega⟩ ⟨2 * a.val + b.val, by
    have ha := a.isLt; have hb := b.isLt; rw [pow_succ]; omega⟩

private lemma adj_upperParent {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : 0 < d.val) :
    (walshMacroGraph k).Adj (.upper d a) (upperParent d a hd) := by
  let d' : Fin k := ⟨d.val - 1, by omega⟩
  let p : Fin (2 ^ d'.val) := ⟨a.val / 2, by
    have ha := a.isLt
    have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
      conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]; rw [pow_succ, mul_comm]
    change a.val / 2 < 2 ^ (d.val - 1); omega⟩
  let b : Fin 2 := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
  have h := walshAdj_of_edge_symm (.uTree d' p b)
  have h1 : (edgeEnds (WalshEdge.uTree (k := k) d' p b)).1 = upperParent d a hd := rfl
  have h2 : (edgeEnds (WalshEdge.uTree (k := k) d' p b)).2 = .upper d a := by
    dsimp [edgeEnds, d', p, b]
    have hgen : ∀ (d1 d2 : Fin (k + 1)) (a1 : Fin (2 ^ d1.val)) (a2 : Fin (2 ^ d2.val)),
        d1.val = d2.val → a1.val = a2.val → WalshEmbNode.upper d1 a1 = WalshEmbNode.upper d2 a2 := by
      rintro ⟨d1, _⟩ ⟨d2, _⟩ ⟨a1, _⟩ ⟨a2, _⟩ hd ha; subst hd; subst ha; rfl
    exact hgen _ _ _ _ (by dsimp; omega) (by dsimp; omega)
  rwa [h1, h2] at h

private lemma adj_lowerParent {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : 0 < d.val) :
    (walshMacroGraph k).Adj (.lower d a) (lowerParent d a hd) := by
  let d' : Fin k := ⟨d.val - 1, by omega⟩
  let p : Fin (2 ^ d'.val) := ⟨a.val / 2, by
    have ha := a.isLt
    have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
      conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]; rw [pow_succ, mul_comm]
    change a.val / 2 < 2 ^ (d.val - 1); omega⟩
  let b : Fin 2 := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
  have h := walshAdj_of_edge_symm (.lTree d' p b)
  have h1 : (edgeEnds (WalshEdge.lTree (k := k) d' p b)).1 = lowerParent d a hd := rfl
  have h2 : (edgeEnds (WalshEdge.lTree (k := k) d' p b)).2 = .lower d a := by
    dsimp [edgeEnds, d', p, b]
    have hgen : ∀ (d1 d2 : Fin (k + 1)) (a1 : Fin (2 ^ d1.val)) (a2 : Fin (2 ^ d2.val)),
        d1.val = d2.val → a1.val = a2.val → WalshEmbNode.lower d1 a1 = WalshEmbNode.lower d2 a2 := by
      rintro ⟨d1, _⟩ ⟨d2, _⟩ ⟨a1, _⟩ ⟨a2, _⟩ hd ha; subst hd; subst ha; rfl
    exact hgen _ _ _ _ (by dsimp; omega) (by dsimp; omega)
  rwa [h1, h2] at h

private lemma adj_upperChild {k : ℕ} (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hd : d.val < k) (b : Fin 2) :
    (walshMacroGraph k).Adj (.upper d a) (upperChild d a hd b) := by
  let d' : Fin k := ⟨d.val, hd⟩
  have h := walshAdj_of_edge (.uTree d' a b)
  exact h

/-- Clause table `walshLit k hk (u, slot)` for `walshHostedSys k hk`. -/
def walshLit (k : ℕ) (hk : 2 ≤ k) : WC k → Fin 3 → WW k × Bool
  | (u, idx) =>
    match u with
    | .upper d a =>
      if hdk : d.val < k then
        -- Internal upper node (`d < k`): 11 active clauses (slots 0..10)
        match idx.val with
        | 0 => clConstF (.upper d a)
        | 1 => if d.val = 0 then clDisj (.upper d a, sUTYp) (.upper d a, sUTYn) (.upper d a, sRootTY)
               else clConstF (.upper d a)
        | 2 => if d.val = 0 then clDisj (.upper d a, sUTX) (.upper d a, sRootTY) (.upper d a, sUInd)
               else clConstF (.upper d a)
        | 3 => if hd : 0 < d.val then clCopy (.upper d a) (.upper d a, sUTX) (upperParent d a hd, sUTX)
               else clConstF (.upper d a)
        | 4 => if hd : 0 < d.val then clCopy (.upper d a) (.upper d a, sUTYp) (upperParent d a hd, sUTYp)
               else clConstF (.upper d a)
        | 5 => if hd : 0 < d.val then clCopy (.upper d a) (.upper d a, sUTYn) (upperParent d a hd, sUTYn)
               else clConstF (.upper d a)
        | 6 => clCopy (.upper d a) (.upper d a, sUIndL) (upperChild d a hdk 0, sUInd)
        | 7 => clCopy (.upper d a) (.upper d a, sUIndR) (upperChild d a hdk 1, sUInd)
        | 8 => clDisj (.upper d a, sUIndL) (.upper d a, sUIndR) (.upper d a, sUInd)
        | 9 => if ha : a.val + 1 < 2 ^ d.val then
                 clCopy (.upper d a) (.upper d a, sURsumN) (.upper d ⟨a.val + 1, ha⟩, sURsum)
               else clConstF (.upper d a)
        | 10 => if a.val + 1 < 2 ^ d.val then
                  clDisj (.upper d a, sUIndR) (.upper d a, sURsumN) (.upper d a, sURsum)
                else clCopy (.upper d a) (.upper d a, sURsum) (.upper d a, sUIndR)
        | _ => clConstF (.upper d a)
      else
        -- Leaf upper node (`d = k`): 18 active clauses (slots 0..17)
        have hd0 : 0 < d.val := by have := d.isLt; omega
        let me : WalshEmbNode k := .upper d a
        match idx.val with
        | 0 => clConstF me
        | 1 => clCopy me (me, sUTX) (upperParent d a hd0, sUTX)
        | 2 => clCopy me (me, sUTYp) (upperParent d a hd0, sUTYp)
        | 3 => clCopy me (me, sUTYn) (upperParent d a hd0, sUTYn)
        | 4 => clMinterm (me, sUInd) (me, sUTX) (me, sMX0) (me, sMX1) (me, sMX2) (me, sMX3) 0
        | 5 => clMinterm (me, sUInd) (me, sUTX) (me, sMX0) (me, sMX1) (me, sMX2) (me, sMX3) 1
        | 6 => clMinterm (me, sUInd) (me, sUTX) (me, sMX0) (me, sMX1) (me, sMX2) (me, sMX3) 2
        | 7 => clMinterm (me, sUInd) (me, sUTX) (me, sMX0) (me, sMX1) (me, sMX2) (me, sMX3) 3
        | 8 => clMinterm (me, sUInd) (me, sUTYp) (me, sMYp0) (me, sMYp1) (me, sMYp2) (me, sMYp3) 0
        | 9 => clMinterm (me, sUInd) (me, sUTYp) (me, sMYp0) (me, sMYp1) (me, sMYp2) (me, sMYp3) 1
        | 10 => clMinterm (me, sUInd) (me, sUTYp) (me, sMYp0) (me, sMYp1) (me, sMYp2) (me, sMYp3) 2
        | 11 => clMinterm (me, sUInd) (me, sUTYp) (me, sMYp0) (me, sMYp1) (me, sMYp2) (me, sMYp3) 3
        | 12 => clMinterm (me, sUInd) (me, sUTYn) (me, sMYn0) (me, sMYn1) (me, sMYn2) (me, sMYn3) 0
        | 13 => clMinterm (me, sUInd) (me, sUTYn) (me, sMYn0) (me, sMYn1) (me, sMYn2) (me, sMYn3) 1
        | 14 => clMinterm (me, sUInd) (me, sUTYn) (me, sMYn0) (me, sMYn1) (me, sMYn2) (me, sMYn3) 2
        | 15 => clMinterm (me, sUInd) (me, sUTYn) (me, sMYn0) (me, sMYn1) (me, sMYn2) (me, sMYn3) 3
        | 16 => if a.val = 2 ^ k - 1 then clDisj (me, sUTYp) (me, sUTYn) (me, sRootTY) else clConstF me
        | 17 => if a.val = 2 ^ k - 1 then clDisj (me, sUH0) (me, sRootTY) (me, sUH0orTY) else clConstF me
        | _ => clConstF me
    | .archUp d =>
      match idx.val with
      | 0 => clConstF (.archUp d)
      | 1 => clCopy (.archUp d) (.archUp d, sABit) (.upper d.castSucc ⟨0, Nat.two_pow_pos _⟩, sURsum)
      | _ => clConstF (.archUp d)
    | .archLow d =>
      match idx.val with
      | 0 => clConstF (.archLow d)
      | 1 => clCopy (.archLow d) (.archLow d, sABit) (.archUp d, sABit)
      | _ => clConstF (.archLow d)
    | .lower d a =>
      let me : WalshEmbNode k := .lower d a
      if hdk : d.val < k then
        -- Internal lower node (`d < k`): 9 active clauses (slots 0..8)
        match idx.val with
        | 0 => clConstF me
        | 1 => if hd : 0 < d.val then
                 if a.val % 2 = 0 then clCopy me (me, sLPar) (lowerParent d a hd, sLPar)
                 else clCopy me (me, sLPar) (lowerParent d a hd, sLParXor)
               else clCopy me (me, sLPar) (me, sCF)
        | 2 => if ha : 0 < a.val then
                 clCopy me (me, sLBit) (.lower d ⟨a.val - 1, by have := a.isLt; omega⟩, sLBit)
               else clCopy me (me, sLBit) (.archLow ⟨d.val, hdk⟩, sABit)
        | 3 => clMinterm (me, sLPar) (me, sLBit) (me, sMXor0) (me, sMXor1) (me, sMXor2) (me, sMXor3) 0
        | 4 => clMinterm (me, sLPar) (me, sLBit) (me, sMXor0) (me, sMXor1) (me, sMXor2) (me, sMXor3) 1
        | 5 => clMinterm (me, sLPar) (me, sLBit) (me, sMXor0) (me, sMXor1) (me, sMXor2) (me, sMXor3) 2
        | 6 => clMinterm (me, sLPar) (me, sLBit) (me, sMXor0) (me, sMXor1) (me, sMXor2) (me, sMXor3) 3
        | 7 => clDisj (me, sMXor1) (me, sMXor2) (me, sLParXor)
        | _ => clConstF me
      else
        -- Leaf lower node (`d = k`): 27 active clauses (slots 0..26)
        have hdeq : d.val = k := by have := d.isLt; omega
        have hd0 : 0 < d.val := by omega
        let upLeaf : WalshEmbNode k := .upper (Fin.last k) ⟨a.val, by simpa [hdeq] using a.isLt⟩
        match idx.val with
        | 0 => clConstF me
        | 1 => if a.val % 2 = 0 then clCopy me (me, sLPar) (lowerParent d a hd0, sLPar)
               else clCopy me (me, sLPar) (lowerParent d a hd0, sLParXor)
        | 2 => clCopy me (me, sLTX) (upLeaf, sUTX)
        | 3 => clCopy me (me, sLTYp) (upLeaf, sUTYp)
        | 4 => clCopy me (me, sLTYn) (upLeaf, sUTYn)
        | 5 => clCopy me (me, sLX) (upLeaf, sMX3)
        | 6 => clCopy me (me, sLYp) (upLeaf, sMYp3)
        | 7 => clCopy me (me, sLYn) (upLeaf, sMYn3)
        | 8 => if a.val = 2 ^ k - 1 then clCopy me (me, sLH0) (upLeaf, sUH0) else clConstF me
        | 9 => clMinterm (me, sLTX) (me, sLPar) (me, sMPN0) (me, sMPN1) (me, sMPN2) (me, sMPN3) 0
        | 10 => clMinterm (me, sLTX) (me, sLPar) (me, sMPN0) (me, sMPN1) (me, sMPN2) (me, sMPN3) 1
        | 11 => clMinterm (me, sLTX) (me, sLPar) (me, sMPN0) (me, sMPN1) (me, sMPN2) (me, sMPN3) 2
        | 12 => clMinterm (me, sLTX) (me, sLPar) (me, sMPN0) (me, sMPN1) (me, sMPN2) (me, sMPN3) 3
        | 13 => clMinterm (me, sLTYp) (me, sLPar) (me, sMQTp0) (me, sMQTp1) (me, sMQTp2) (me, sMQTp3) 0
        | 14 => clMinterm (me, sLTYp) (me, sLPar) (me, sMQTp0) (me, sMQTp1) (me, sMQTp2) (me, sMQTp3) 1
        | 15 => clMinterm (me, sLTYp) (me, sLPar) (me, sMQTp0) (me, sMQTp1) (me, sMQTp2) (me, sMQTp3) 2
        | 16 => clMinterm (me, sLTYp) (me, sLPar) (me, sMQTp0) (me, sMQTp1) (me, sMQTp2) (me, sMQTp3) 3
        | 17 => clMinterm (me, sLTYn) (me, sLPar) (me, sMQTn0) (me, sMQTn1) (me, sMQTn2) (me, sMQTn3) 0
        | 18 => clMinterm (me, sLTYn) (me, sLPar) (me, sMQTn0) (me, sMQTn1) (me, sMQTn2) (me, sMQTn3) 1
        | 19 => clMinterm (me, sLTYn) (me, sLPar) (me, sMQTn0) (me, sMQTn1) (me, sMQTn2) (me, sMQTn3) 2
        | 20 => clMinterm (me, sLTYn) (me, sLPar) (me, sMQTn0) (me, sMQTn1) (me, sMQTn2) (me, sMQTn3) 3
        | 21 => clDisj (me, sMQTp1) (me, sMQTn3) (me, sLQ)
        | 22 => clDisj (me, sMQTp3) (me, sMQTn1) (me, sLT)
        | 23 => clDisj (me, sLYp) (me, sMPN3) (me, sLLeafLHS)
        | 24 => clDisj (me, sLYn) (me, sMPN1) (me, sLLeafRHS)
        | 25 =>
          if h1 : 1 ≤ a.val ∧ a.val + 2 ≤ 2 ^ k - 1 then
            clCopy me (me, sLNextX) (.lower d ⟨a.val + 1,
              Nat.lt_of_lt_of_eq (show a.val + 1 < 2 ^ k by omega) (congrArg (2 ^ ·) hdeq.symm)⟩, sLX)
          else if h2 : a.val = 2 ^ k - 2 then
            clCopy me (me, sLNextX) (.lower d ⟨a.val + 1, by
              have : 4 ≤ 2 ^ k := by
                calc 4 = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
              exact Nat.lt_of_lt_of_eq (show a.val + 1 < 2 ^ k by omega) (congrArg (2 ^ ·) hdeq.symm)⟩, sLH0)
          else clConstF me
        | 26 =>
          if 1 ≤ a.val ∧ a.val ≤ 2 ^ k - 2 then
            clDisj (me, sLNextX) (me, sLT) (me, sLShiftLHS)
          else clConstF me
        | _ => clConstF me
    | .doub s =>
      let me : WalshEmbNode k := .doub s
      match idx.val with
      | 0 => clConstF me
      | 1 => if hs : s.val = 0 then
               clCopy me (me, sDIn) (.upper (Fin.last k) ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩, sUH0)
             else clCopy me (me, sDIn) (.doub ⟨s.val - 1, by have := s.isLt; omega⟩, sDOut)
      | 2 => clDisj (me, sDIn) (me, sDCopy) (me, sDOut)
      | 3 => if s.val = k - 1 then clConstT (me, sDOut) else clConstF me
      | _ => clConstF me

/-- Equality table `walshEqn k (u, slot)` (always intra-node at `u`!). -/
def walshEqn (k : ℕ) : WE k → WW k × WW k
  | (u, slot) =>
    match u with
    | .lower d a =>
      if d.val = k then
        match slot.val with
        | 0 => ((.lower d a, sLLeafLHS), (.lower d a, sLLeafRHS))
        | _ => if 1 ≤ a.val ∧ a.val ≤ 2 ^ k - 2 then
                 ((.lower d a, sLShiftLHS), (.lower d a, sLQ))
               else ((.lower d a, sCF), (.lower d a, sCF))
      else ((.lower d a, sCF), (.lower d a, sCF))
    | .doub s =>
      match slot.val with
      | 0 => ((.doub s, sDIn), (.doub s, sDCopy))
      | _ => ((.doub s, sCF), (.doub s, sCF))
    | _ => ((u, sCF), (u, sCF))

-- Helper lemmas verifying that every clause touches only `u` and at most one `M`-neighbor `v`!
private lemma clause_local_self {k : ℕ} (u : WalshEmbNode k) (f : Fin 3 → WW k × Bool)
    (h : ∀ j, (f j).1.1 = u) :
    (∀ j, u = (f j).1.1 ∨ (walshMacroGraph k).Adj u (f j).1.1) ∧
    (∀ i j, (f i).1.1 = (f j).1.1 ∨ (walshMacroGraph k).Adj (f i).1.1 (f j).1.1) :=
  ⟨fun j => Or.inl (h j).symm, fun i j => Or.inl ((h i).trans (h j).symm)⟩

private lemma clause_local_copy {k : ℕ} (u v : WalshEmbNode k) (sx sy : Fin NW)
    (huv : u = v ∨ (walshMacroGraph k).Adj u v) :
    let f := clCopy u (u, sx) (v, sy)
    (∀ j, u = (f j).1.1 ∨ (walshMacroGraph k).Adj u (f j).1.1) ∧
    (∀ i j, (f i).1.1 = (f j).1.1 ∨ (walshMacroGraph k).Adj (f i).1.1 (f j).1.1) := by
  have hvu : v = u ∨ (walshMacroGraph k).Adj v u := by
    rcases huv with rfl | h; exact Or.inl rfl; exact Or.inr ((walshMacroGraph k).symm.symm _ _ h)
  constructor
  · intro j; fin_cases j <;> simp [clCopy, huv]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [clCopy, huv, hvu]

private lemma walshLit_local (k : ℕ) (hk : 2 ≤ k) (c : WC k) :
    (∀ j, c.1 = (walshLit k hk c j).1.1 ∨ (walshMacroGraph k).Adj c.1 (walshLit k hk c j).1.1) ∧
    (∀ i j, (walshLit k hk c i).1.1 = (walshLit k hk c j).1.1 ∨
      (walshMacroGraph k).Adj (walshLit k hk c i).1.1 (walshLit k hk c j).1.1) := by
  rcases c with ⟨u, ⟨idx, hidx⟩⟩
  have hself : ∀ (f : Fin 3 → WW k × Bool), (∀ j, (f j).1.1 = u) →
      (∀ j, u = (f j).1.1 ∨ (walshMacroGraph k).Adj u (f j).1.1) ∧
      (∀ i j, (f i).1.1 = (f j).1.1 ∨ (walshMacroGraph k).Adj (f i).1.1 (f j).1.1) :=
    clause_local_self u
  have hclCF : (∀ j, (clConstF u j).1.1 = u) := fun j => by fin_cases j <;> rfl
  have hclCT : ∀ s, (∀ j, (clConstT (u, s) j).1.1 = u) := fun s j => by fin_cases j <;> rfl
  have hclD : ∀ s1 s2 s3, (∀ j, (clDisj (u, s1) (u, s2) (u, s3) j).1.1 = u) := fun _ _ _ j => by fin_cases j <;> rfl
  have hclM : ∀ s1 s2 m0 m1 m2 m3 t,
      (∀ j, (clMinterm (u, s1) (u, s2) (u, m0) (u, m1) (u, m2) (u, m3) t j).1.1 = u) := by
    intro _ _ _ _ _ _ t j; fin_cases t <;> fin_cases j <;> rfl
  cases u with
  | upper d a =>
    by_cases hdk : d.val < k
    · interval_cases idx <;> (dsimp [walshLit, NC]; simp only [hdk, ↓reduceDIte])
      · exact hself _ hclCF
      · split_ifs; exact hself _ (hclD _ _ _); exact hself _ hclCF
      · split_ifs; exact hself _ (hclD _ _ _); exact hself _ hclCF
      · split_ifs with hd; exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a hd)); exact hself _ hclCF
      · split_ifs with hd; exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a hd)); exact hself _ hclCF
      · split_ifs with hd; exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a hd)); exact hself _ hclCF
      · exact clause_local_copy _ _ _ _ (Or.inr (adj_upperChild d a hdk 0))
      · exact clause_local_copy _ _ _ _ (Or.inr (adj_upperChild d a hdk 1))
      · exact hself _ (hclD _ _ _)
      · split_ifs with ha
        · exact clause_local_copy _ _ _ _ (Or.inr (walshAdj_of_edge (.uHoriz d a.val ha)))
        · exact hself _ hclCF
      · split_ifs
        · exact hself _ (hclD _ _ _)
        · exact clause_local_copy _ _ _ _ (Or.inl rfl)
      all_goals exact hself _ hclCF
    · interval_cases idx <;> (dsimp [walshLit, NC]; simp only [hdk, ↓reduceDIte])
      · exact hself _ hclCF
      · exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a _))
      · exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a _))
      · exact clause_local_copy _ _ _ _ (Or.inr (adj_upperParent d a _))
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · split_ifs; exact hself _ (hclD _ _ _); exact hself _ hclCF
      · split_ifs; exact hself _ (hclD _ _ _); exact hself _ hclCF
      all_goals exact hself _ hclCF
  | archUp d =>
    interval_cases idx <;> dsimp [walshLit, NC]
    · exact hself _ hclCF
    · exact clause_local_copy _ _ _ _ (Or.inr (walshAdj_of_edge (.archTop d)))
    all_goals exact hself _ hclCF
  | archLow d =>
    interval_cases idx <;> dsimp [walshLit, NC]
    · exact hself _ hclCF
    · exact clause_local_copy _ _ _ _ (Or.inr (walshAdj_of_edge_symm (.archVert d)))
    all_goals exact hself _ hclCF
  | lower d a =>
    by_cases hdk : d.val < k
    · interval_cases idx <;> (dsimp [walshLit, NC]; simp only [hdk, ↓reduceDIte])
      · exact hself _ hclCF
      · split_ifs with hd
        · exact clause_local_copy _ _ _ _ (Or.inr (adj_lowerParent d a hd))
        · exact clause_local_copy _ _ _ _ (Or.inr (adj_lowerParent d a hd))
        · exact clause_local_copy _ _ _ _ (Or.inl rfl)
      · split_ifs with ha
        · have hadj : (walshMacroGraph k).Adj (.lower d a) (.lower d ⟨a.val - 1, by have := a.isLt; omega⟩) := by
            have h := walshAdj_of_edge_symm (.lHoriz d (a.val - 1) (by have := a.isLt; omega))
            have h1 : (edgeEnds (WalshEdge.lHoriz d (a.val - 1) (by have := a.isLt; omega))).2 = .lower d a := by
              dsimp [edgeEnds]; congr 1; apply Fin.ext; dsimp; omega
            rwa [h1] at h
          exact clause_local_copy _ _ _ _ (Or.inr hadj)
        · have ha0 : a = ⟨0, Nat.two_pow_pos _⟩ := Fin.ext (by dsimp only; omega)
          have hadj : (walshMacroGraph k).Adj (.lower d a) (.archLow ⟨d.val, hdk⟩) := by
            have h := walshAdj_of_edge_symm (.archBot ⟨d.val, hdk⟩)
            have h1 : (edgeEnds (WalshEdge.archBot (k := k) ⟨d.val, hdk⟩)).2 = .lower d a := by
              dsimp [edgeEnds]; rw [ha0]; rfl
            rwa [h1] at h
          exact clause_local_copy _ _ _ _ (Or.inr hadj)
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclD _ _ _)
      all_goals exact hself _ hclCF
    · have hdeq : d = Fin.last k := Fin.ext (by have := d.isLt; dsimp only [Fin.val_last]; omega)
      have hleafAdj : (walshMacroGraph k).Adj (.lower d a)
          (.upper (Fin.last k) ⟨a.val, by simpa [show d.val = k by rw [hdeq]; rfl] using a.isLt⟩) := by
        have h := walshAdj_of_edge_symm (.leafVert ⟨a.val, by simpa [show d.val = k by rw [hdeq]; rfl] using a.isLt⟩)
        have h1 : (edgeEnds (WalshEdge.leafVert (k := k) ⟨a.val, by simpa [show d.val = k by rw [hdeq]; rfl] using a.isLt⟩)).2 = .lower d a := by
          dsimp [edgeEnds]; cases hdeq; rfl
        rwa [h1] at h
      interval_cases idx <;> (dsimp [walshLit, NC]; simp only [hdk, ↓reduceDIte])
      · exact hself _ hclCF
      · split_ifs
        · exact clause_local_copy _ _ _ _ (Or.inr (adj_lowerParent d a _))
        · exact clause_local_copy _ _ _ _ (Or.inr (adj_lowerParent d a _))
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · exact clause_local_copy _ _ _ _ (Or.inr hleafAdj)
      · split_ifs; exact clause_local_copy _ _ _ _ (Or.inr hleafAdj); exact hself _ hclCF
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclM _ _ _ _ _ _ 0)
      · exact hself _ (hclM _ _ _ _ _ _ 1)
      · exact hself _ (hclM _ _ _ _ _ _ 2)
      · exact hself _ (hclM _ _ _ _ _ _ 3)
      · exact hself _ (hclD _ _ _)
      · exact hself _ (hclD _ _ _)
      · exact hself _ (hclD _ _ _)
      · exact hself _ (hclD _ _ _)
      · split_ifs with h1 h2
        · exact clause_local_copy _ _ _ _ (Or.inr (walshAdj_of_edge (.lHoriz d a.val (Nat.lt_of_lt_of_eq (show a.val + 1 < 2 ^ k by omega) (congrArg (2 ^ ·) (by rw [hdeq]; rfl : k = d.val))))))
        · exact clause_local_copy _ _ _ _ (Or.inr (walshAdj_of_edge (.lHoriz d a.val (by
            have : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hk)
            exact Nat.lt_of_lt_of_eq (show a.val + 1 < 2 ^ k by omega) (congrArg (2 ^ ·) (by rw [hdeq]; rfl : k = d.val))))))
        · exact hself _ hclCF
      · split_ifs <;> [exact hself _ (hclD _ _ _); exact hself _ hclCF]
  | doub s =>
    interval_cases idx <;> simp only [walshLit]
    · exact hself _ hclCF
    · split_ifs with hs
      · have hs0 : s = ⟨0, by omega⟩ := Fin.ext hs
        have hadj : (walshMacroGraph k).Adj (.doub s)
            (.upper (Fin.last k) ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩) := by
          have h := walshAdj_of_edge_symm (.doubStart (show 0 < k by omega))
          have h1 : (edgeEnds (WalshEdge.doubStart (k := k) (show 0 < k by omega))).2 = .doub s := by
            dsimp [edgeEnds]; rw [hs0]
          rwa [h1] at h
        exact clause_local_copy _ _ _ _ (Or.inr hadj)
      · have hs_pos : 0 < s.val := Nat.pos_of_ne_zero hs
        have hs1 : s.val - 1 + 1 < k := by have := s.isLt; omega
        have hadj : (walshMacroGraph k).Adj (.doub s) (.doub ⟨s.val - 1, by have := s.isLt; omega⟩) := by
          have h := walshAdj_of_edge_symm (.doubStep (s.val - 1) hs1)
          have h1 : (edgeEnds (WalshEdge.doubStep (k := k) (s.val - 1) hs1)).2 = .doub s := by
            dsimp [edgeEnds]; congr 1; apply Fin.ext; dsimp; omega
          rwa [h1] at h
        exact clause_local_copy _ _ _ _ (Or.inr hadj)
    · exact hself _ (hclD _ _ _)
    · split_ifs <;> [exact hself _ (hclCT _); exact hself _ hclCF]
    all_goals exact hself _ hclCF

/-- The `HostedSys (walshMacroGraph k)` compiling the structured `q = r^(r-1)` local-leaf Walsh system! -/
def walshHostedSys (k : ℕ) (hk : 2 ≤ k) : HostedSys (walshMacroGraph k) (WW k) (WC k) (WE k) where
  sys := { lit := walshLit k hk, eqn := walshEqn k }
  hostW := Prod.fst
  hostC := Prod.fst
  hostE := Prod.fst
  clause_local := fun c j => (walshLit_local k hk c).1 j
  clause_pair_local := fun c i j => (walshLit_local k hk c).2 i j
  eqn_local1 := fun e => by
    left; rcases e with ⟨u, slot⟩; cases u <;> simp only [walshEqn] <;> (try split_ifs) <;> rcases slot with ⟨sv, _⟩ <;> (interval_cases sv <;> rfl)
  eqn_local2 := fun e => by
    left; rcases e with ⟨u, slot⟩; cases u <;> simp only [walshEqn] <;> (try split_ifs) <;> rcases slot with ⟨sv, _⟩ <;> (interval_cases sv <;> rfl)

/-- Exact fiber size per macro-node in `localGraph (walshHostedSys k hk)`: `258`! -/
lemma walshHosted_fiber_card (k : ℕ) (hk : 2 ≤ k) (u : WalshEmbNode k) :
    (Finset.univ.filter fun x : LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3 =>
      localHost (walshHostedSys k hk) x = u).card = 258 := by
  let H := walshHostedSys k hk
  let e : {x : LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3 // localHost H x = u} ≃
      (Unit ⊕ ((Fin NW ⊕ Fin NE) × Bool) ⊕ Fin NC) × Fin 3 :=
    { toFun := fun ⟨x, hx⟩ => match x with
        | (Sum.inl _, r) => (Sum.inl (), r)
        | (Sum.inr (Sum.inl (Sum.inl (_, sw), b)), r) => (Sum.inr (Sum.inl (Sum.inl sw, b)), r)
        | (Sum.inr (Sum.inl (Sum.inr (_, se), b)), r) => (Sum.inr (Sum.inl (Sum.inr se, b)), r)
        | (Sum.inr (Sum.inr (_, sc)), r) => (Sum.inr (Sum.inr sc), r)
      invFun := fun
        | (Sum.inl (), r) => ⟨(Sum.inl u, r), rfl⟩
        | (Sum.inr (Sum.inl (Sum.inl sw, b)), r) => ⟨(Sum.inr (Sum.inl (Sum.inl (u, sw), b)), r), rfl⟩
        | (Sum.inr (Sum.inl (Sum.inr se, b)), r) => ⟨(Sum.inr (Sum.inl (Sum.inr (u, se), b)), r), rfl⟩
        | (Sum.inr (Sum.inr sc), r) => ⟨(Sum.inr (Sum.inr (u, sc)), r), by rfl⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨v | ⟨⟨⟨v, sw⟩ | ⟨v, se⟩, b⟩ | ⟨v, sc⟩⟩, r⟩ <;>
        (dsimp [localHost, hostWire, H, walshHostedSys] at hx; subst hx; rfl)
      right_inv := fun x => by
        rcases x with ⟨⟨⟩ | ⟨⟨sw | se, b⟩ | sc⟩, r⟩ <;> rfl }
  have h1 : (Finset.univ.filter fun x : LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3 =>
      localHost H x = u).card = Fintype.card {x // localHost H x = u} := (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e]
  simp [NW, NC, NE]

/-! ### Part 3: Soundness of `walshHostedSys` → `StructuredWalshSol k` → `eventMass = 1 / r^(r-1)` -/

private lemma ok_constF {k : ℕ} {τ : WW k → Bool} {u : WalshEmbNode k}
    (h : ∃! j : Fin 3, Sectors.Holds τ (clConstF u j)) : τ (u, sCF) = false := by
  rcases h with ⟨j, hj, huniq⟩
  by_contra hne
  have ht : τ (u, sCF) = true := by cases hx : τ (u, sCF) <;> simp_all
  have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clConstF, sCF] at ht ⊢; exact ht)
  have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clConstF, sCF] at ht ⊢; exact ht)
  exact absurd (h0.trans h1.symm) (by decide)

private lemma ok_constT {k : ℕ} {τ : WW k → Bool} {w : WW k}
    (h : ∃! j : Fin 3, Sectors.Holds τ (clConstT w j)) : τ w = true := by
  rcases h with ⟨j, hj, huniq⟩
  by_contra hne
  have hf : τ w = false := by cases hx : τ w <;> simp_all
  have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clConstT, hf])
  have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clConstT, hf])
  exact absurd (h0.trans h1.symm) (by decide)

private lemma ok_copy {k : ℕ} {τ : WW k → Bool} {u : WalshEmbNode k} {x y : WW k}
    (hcf : τ (u, sCF) = false)
    (h : ∃! j : Fin 3, Sectors.Holds τ (clCopy u x y j)) : τ x = τ y := by
  rcases h with ⟨j, hj, huniq⟩
  cases hx : τ x <;> cases hy : τ y
  · rfl
  · exfalso
    have h0 : ¬ Sectors.Holds τ (clCopy u x y 0) := by simp [Sectors.Holds, clCopy, hx]
    have h1 : ¬ Sectors.Holds τ (clCopy u x y 1) := by simp [Sectors.Holds, clCopy, hy]
    have h2 : ¬ Sectors.Holds τ (clCopy u x y 2) := by simp [Sectors.Holds, clCopy, sCF] at hcf ⊢; exact hcf
    fin_cases j
    · exact h0 hj
    · exact h1 hj
    · exact h2 hj
  · exfalso
    have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clCopy, hx])
    have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clCopy, hy])
    exact absurd (h0.trans h1.symm) (by decide)
  · rfl

private lemma ok_disj {k : ℕ} {τ : WW k → Bool} {x y z : WW k}
    (h : ∃! j : Fin 3, Sectors.Holds τ (clDisj x y z j)) :
    ¬ (τ x = true ∧ τ y = true) ∧ τ z = (τ x || τ y) := by
  rcases h with ⟨j, hj, huniq⟩
  cases hx : τ x <;> cases hy : τ y <;> cases hz : τ z <;> simp
  · exfalso
    have h0 : ¬ Sectors.Holds τ (clDisj x y z 0) := by simp [Sectors.Holds, clDisj, hx]
    have h1 : ¬ Sectors.Holds τ (clDisj x y z 1) := by simp [Sectors.Holds, clDisj, hy]
    have h2 : ¬ Sectors.Holds τ (clDisj x y z 2) := by simp [Sectors.Holds, clDisj, hz]
    fin_cases j
    · exact h0 hj
    · exact h1 hj
    · exact h2 hj
  · exfalso
    have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clDisj, hy])
    have h2 : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clDisj, hz])
    exact absurd (h1.trans h2.symm) (by decide)
  · exfalso
    have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clDisj, hx])
    have h2 : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clDisj, hz])
    exact absurd (h0.trans h2.symm) (by decide)
  · exfalso
    have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clDisj, hx])
    have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clDisj, hy])
    exact absurd (h0.trans h1.symm) (by decide)
  · exfalso
    have h0 : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clDisj, hx])
    have h1 : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clDisj, hy])
    exact absurd (h0.trans h1.symm) (by decide)

private lemma ok_minterm {k : ℕ} {τ : WW k → Bool} {x y m0 m1 m2 m3 : WW k}
    (h0 : ∃! j : Fin 3, Sectors.Holds τ (clMinterm x y m0 m1 m2 m3 0 j))
    (h1 : ∃! j : Fin 3, Sectors.Holds τ (clMinterm x y m0 m1 m2 m3 1 j))
    (h2 : ∃! j : Fin 3, Sectors.Holds τ (clMinterm x y m0 m1 m2 m3 2 j))
    (h3 : ∃! j : Fin 3, Sectors.Holds τ (clMinterm x y m0 m1 m2 m3 3 j)) :
    τ m0 = (!τ x && !τ y) ∧ τ m1 = (τ x && !τ y) ∧ τ m2 = (!τ x && τ y) ∧ τ m3 = (τ x && τ y) := by
  have c0 := ok_disj (x := m1) (y := m3) (z := x) h0
  have c2 := ok_disj (x := m2) (y := m3) (z := y) h2
  -- Also extract the two negated clauses `h1` and `h3`:
  have c1 : ¬ (τ m0 = true ∧ τ m2 = true) ∧ (!τ x) = (τ m0 || τ m2) := by
    rcases h1 with ⟨j, hj, huniq⟩
    cases hm0 : τ m0 <;> cases hm2 : τ m2 <;> cases hx : τ x <;> simp
    · exfalso; fin_cases j <;> simp_all [Sectors.Holds, clMinterm]
    · exfalso
      have ha : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm2])
      have hb : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clMinterm, hx])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clMinterm, hx])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm2])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm2])
      exact absurd (ha.trans hb.symm) (by decide)
  have c3 : ¬ (τ m0 = true ∧ τ m1 = true) ∧ (!τ y) = (τ m0 || τ m1) := by
    rcases h3 with ⟨j, hj, huniq⟩
    cases hm0 : τ m0 <;> cases hm1 : τ m1 <;> cases hy : τ y <;> simp
    · exfalso; fin_cases j <;> simp_all [Sectors.Holds, clMinterm]
    · exfalso
      have ha : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm1])
      have hb : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clMinterm, hy])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (2 : Fin 3) = j := huniq 2 (by simp [Sectors.Holds, clMinterm, hy])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm1])
      exact absurd (ha.trans hb.symm) (by decide)
    · exfalso
      have ha : (0 : Fin 3) = j := huniq 0 (by simp [Sectors.Holds, clMinterm, hm0])
      have hb : (1 : Fin 3) = j := huniq 1 (by simp [Sectors.Holds, clMinterm, hm1])
      exact absurd (ha.trans hb.symm) (by decide)
  cases hx : τ x <;> cases hy : τ y <;> cases hm0 : τ m0 <;> cases hm1 : τ m1 <;>
    cases hm2 : τ m2 <;> cases hm3 : τ m3 <;> simp_all

-- Converse helpers for completeness!
private lemma holds_constF {k : ℕ} {τ : WW k → Bool} {u : WalshEmbNode k}
    (h : τ (u, sCF) = false) : ∃! j : Fin 3, Sectors.Holds τ (clConstF u j) :=
  ⟨2, by simp [Sectors.Holds, clConstF, sCF] at h ⊢; exact h, fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clConstF, sCF]⟩

private lemma holds_constT {k : ℕ} {τ : WW k → Bool} {w : WW k}
    (h : τ w = true) : ∃! j : Fin 3, Sectors.Holds τ (clConstT w j) :=
  ⟨2, by simp [Sectors.Holds, clConstT, h], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clConstT]⟩

private lemma holds_copy {k : ℕ} {τ : WW k → Bool} {u : WalshEmbNode k} {x y : WW k}
    (hcf : τ (u, sCF) = false) (heq : τ x = τ y) :
    ∃! j : Fin 3, Sectors.Holds τ (clCopy u x y j) := by
  cases hx : τ x
  · rw [hx] at heq
    exact ⟨1, by simp [Sectors.Holds, clCopy, heq.symm], fun j hj => by
      fin_cases j <;> simp_all [Sectors.Holds, clCopy]⟩
  · rw [hx] at heq
    exact ⟨0, by simp [Sectors.Holds, clCopy, hx], fun j hj => by
      fin_cases j <;> simp_all [Sectors.Holds, clCopy]⟩

private lemma holds_disj {k : ℕ} {τ : WW k → Bool} {x y z : WW k}
    (hdisj : ¬ (τ x = true ∧ τ y = true)) (hz : τ z = (τ x || τ y)) :
    ∃! j : Fin 3, Sectors.Holds τ (clDisj x y z j) := by
  cases hx : τ x <;> cases hy : τ y <;> simp_all
  · exact ⟨2, by simp [Sectors.Holds, clDisj, hz], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clDisj]⟩
  · exact ⟨1, by simp [Sectors.Holds, clDisj, hy], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clDisj]⟩
  · exact ⟨0, by simp [Sectors.Holds, clDisj, hx], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clDisj]⟩

private lemma holds_minterm {k : ℕ} {τ : WW k → Bool} {x y m0 m1 m2 m3 : WW k}
    (h0 : τ m0 = (!τ x && !τ y)) (h1 : τ m1 = (τ x && !τ y))
    (h2 : τ m2 = (!τ x && τ y)) (h3 : τ m3 = (τ x && τ y)) (t : Fin 4) :
    ∃! j : Fin 3, Sectors.Holds τ (clMinterm x y m0 m1 m2 m3 t j) := by
  fin_cases t <;> cases hx : τ x <;> cases hy : τ y <;> simp_all
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hx], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hx], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨0, by simp [Sectors.Holds, clMinterm, h1], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨1, by simp [Sectors.Holds, clMinterm, h3], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨0, by simp [Sectors.Holds, clMinterm, h0], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨1, by simp [Sectors.Holds, clMinterm, h2], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hx], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hx], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hy], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨0, by simp [Sectors.Holds, clMinterm, h2], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hy], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨1, by simp [Sectors.Holds, clMinterm, h3], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨0, by simp [Sectors.Holds, clMinterm, h0], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hy], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨1, by simp [Sectors.Holds, clMinterm, h1], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩
  · exact ⟨2, by simp [Sectors.Holds, clMinterm, hy], fun j hj => by fin_cases j <;> simp_all [Sectors.Holds, clMinterm]⟩

/-- Trial-level decoding lemma: every `τ : WW k → Bool` satisfying `(walshHostedSys k hk).sys.Ok τ`
decodes cleanly to the exact local-leaf Walsh relations on every leaf `i : Fin (2 ^ k)`! -/
private lemma walshOk_decode (k : ℕ) (hk : 2 ≤ k) {τ : WW k → Bool}
    (hok : (walshHostedSys k hk).sys.Ok τ) :
    let uLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .upper (Fin.last k) i
    let lLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .lower (Fin.last k) i
    let _root : WalshEmbNode k := .upper ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩
    let lastIdx : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
    -- 1. Pairwise disjointness at leaf `i` for equalities:
    (∀ i : Fin (2 ^ k),
      (¬ (τ (lLeaf i, sLYp) = true ∧ τ (lLeaf i, sMPN3) = true)) ∧
      τ (lLeaf i, sLLeafLHS) = (τ (lLeaf i, sLYp) || τ (lLeaf i, sMPN3)) ∧
      (¬ (τ (lLeaf i, sLYn) = true ∧ τ (lLeaf i, sMPN1) = true)) ∧
      τ (lLeaf i, sLLeafRHS) = (τ (lLeaf i, sLYn) || τ (lLeaf i, sMPN1)) ∧
      τ (lLeaf i, sLYp) = τ (uLeaf i, sMYp3) ∧
      τ (lLeaf i, sLYn) = τ (uLeaf i, sMYn3) ∧
      τ (lLeaf i, sLX) = τ (uLeaf i, sMX3)) ∧
    -- 2. Pointwise Walsh identities for `P_i - N_i` and `Q_i - T_i`:
    (∀ i : Fin (2 ^ k),
      ((if τ (lLeaf i, sMPN1) = true then (1 : ℝ) else 0) -
       (if τ (lLeaf i, sMPN3) = true then (1 : ℝ) else 0)) =
        ∑ j : Fin (2 ^ k), (W (addrOf i) (addrOf j) : ℝ) *
          (if τ (uLeaf j, sMX3) = true then (1 : ℝ) else 0)) ∧
    (∀ i : Fin (2 ^ k),
      ((if τ (lLeaf i, sLQ) = true then (1 : ℝ) else 0) -
       (if τ (lLeaf i, sLT) = true then (1 : ℝ) else 0)) =
        ∑ j : Fin (2 ^ k), (W (addrOf i) (addrOf j) : ℝ) *
          ((if τ (uLeaf j, sMYp3) = true then (1 : ℝ) else 0) -
           (if τ (uLeaf j, sMYn3) = true then (1 : ℝ) else 0))) ∧
    -- 3. Shifted leaf disjointness:
    (∀ i : ℕ, 1 ≤ i → (hi : i ≤ 2 ^ k - 3) →
      ¬ (τ (uLeaf ⟨i + 1, by have : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hk); omega⟩, sMX3) = true ∧
         τ (lLeaf ⟨i, by have := Nat.two_pow_pos k; omega⟩, sLT) = true) ∧
      τ (lLeaf ⟨i, by have := Nat.two_pow_pos k; omega⟩, sLShiftLHS) =
        (τ (uLeaf ⟨i + 1, by have : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by decide) hk); omega⟩, sMX3) ||
         τ (lLeaf ⟨i, by have := Nat.two_pow_pos k; omega⟩, sLT))) ∧
    -- 4. Top shift disjointness:
    (¬ (τ (uLeaf lastIdx, sUH0) = true ∧
        τ (lLeaf ⟨2 ^ k - 2, by have := Nat.two_pow_pos k; omega⟩, sLT) = true) ∧
     τ (lLeaf ⟨2 ^ k - 2, by have := Nat.two_pow_pos k; omega⟩, sLShiftLHS) =
       (τ (uLeaf lastIdx, sUH0) ||
        τ (lLeaf ⟨2 ^ k - 2, by have := Nat.two_pow_pos k; omega⟩, sLT))) ∧
    -- 5. Doubling chain relations:
    (τ (.doub ⟨0, by omega⟩, sDIn) = τ (uLeaf lastIdx, sUH0) ∧
     (∀ s : Fin k, ¬ (τ (.doub s, sDIn) = true ∧ τ (.doub s, sDCopy) = true) ∧
       τ (.doub s, sDOut) = (τ (.doub s, sDIn) || τ (.doub s, sDCopy))) ∧
     (∀ s : ℕ, (hs : s + 1 < k) → τ (.doub ⟨s + 1, hs⟩, sDIn) = τ (.doub ⟨s, by omega⟩, sDOut)) ∧
     τ (.doub ⟨k - 1, by omega⟩, sDOut) = true) := by
  have hr4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  -- 0. Every node's `cF` is `false`!
  have hcf : ∀ u : WalshEmbNode k, τ (u, sCF) = false := fun u => by
    have hc := hok (u, ⟨0, by decide⟩)
    cases u with
    | upper d a => dsimp [walshHostedSys, walshLit] at hc; split_ifs at hc <;> exact ok_constF hc
    | lower d a => dsimp [walshHostedSys, walshLit] at hc; split_ifs at hc <;> exact ok_constF hc
    | archUp d => exact ok_constF hc
    | archLow d => exact ok_constF hc
    | doub s => exact ok_constF hc
  -- 1. Root tags `tX, tYp, tYn` are pairwise disjoint and `uInd root = tX || tYp || tYn`!
  let root : WalshEmbNode k := .upper ⟨0, Nat.succ_pos k⟩ ⟨0, by simp⟩
  have hroot_ty : ¬ (τ (root, sUTYp) = true ∧ τ (root, sUTYn) = true) ∧
      τ (root, sRootTY) = (τ (root, sUTYp) || τ (root, sUTYn)) := by
    have hc := hok (root, ⟨1, by decide⟩)
    have hdk : (0 : ℕ) < k := by omega
    dsimp [walshHostedSys, walshLit, root] at hc
    simp only [hdk, ↓reduceDIte] at hc
    exact ok_disj hc
  have hroot_ind : ¬ (τ (root, sUTX) = true ∧ τ (root, sRootTY) = true) ∧
      τ (root, sUInd) = (τ (root, sUTX) || τ (root, sRootTY)) := by
    have hc := hok (root, ⟨2, by decide⟩)
    have hdk : (0 : ℕ) < k := by omega
    dsimp [walshHostedSys, walshLit, root] at hc
    simp only [hdk, ↓reduceDIte] at hc
    exact ok_disj hc
  -- 2. Tags `uTX, uTYp, uTYn` are constant across the entire upper tree!
  have huTags : ∀ (d : Fin (k + 1)) (a : Fin (2 ^ d.val)),
      τ (.upper d a, sUTX) = τ (root, sUTX) ∧
      τ (.upper d a, sUTYp) = τ (root, sUTYp) ∧
      τ (.upper d a, sUTYn) = τ (root, sUTYn) := by
    intro d; rcases d with ⟨dv, hdv⟩
    induction dv with
    | zero =>
      intro a
      have ha : a = ⟨0, by simp⟩ := Fin.ext (by have h0 : a.val < 1 := Nat.lt_of_lt_of_eq a.isLt (pow_zero 2); dsimp only; omega)
      subst ha; exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro a
      have hd0 : 0 < m + 1 := Nat.succ_pos m
      have hpar := ih (by omega) ⟨a.val / 2, by have ha := Nat.lt_of_lt_of_eq a.isLt (pow_succ 2 m); change a.val / 2 < 2 ^ m; omega⟩
      have hstep : τ (.upper ⟨m + 1, hdv⟩ a, sUTX) = τ (upperParent ⟨m + 1, hdv⟩ a hd0, sUTX) ∧
          τ (.upper ⟨m + 1, hdv⟩ a, sUTYp) = τ (upperParent ⟨m + 1, hdv⟩ a hd0, sUTYp) ∧
          τ (.upper ⟨m + 1, hdv⟩ a, sUTYn) = τ (upperParent ⟨m + 1, hdv⟩ a hd0, sUTYn) := by
        by_cases hdk : m + 1 < k
        · refine ⟨?_, ?_, ?_⟩
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨3, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨4, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨5, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
        · refine ⟨?_, ?_, ?_⟩
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨1, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨2, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
          · have hc := hok (.upper ⟨m + 1, hdv⟩ a, ⟨3, by decide⟩)
            dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
            exact ok_copy (hcf _) hc
      have hpeq : upperParent ⟨m + 1, hdv⟩ a hd0 = .upper ⟨m, by omega⟩ ⟨a.val / 2, by
          have ha := Nat.lt_of_lt_of_eq a.isLt (pow_succ 2 m); change a.val / 2 < 2 ^ m; omega⟩ := rfl
      rw [hpeq] at hstep
      exact ⟨hstep.1.trans hpar.1, hstep.2.1.trans hpar.2.1, hstep.2.2.trans hpar.2.2⟩
  -- 3. Upper tree indicator split: for `d < k`, `uInd (d, a)` is the disjoint union of its two children!
  have huSplit : ∀ (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) (hdk : d.val < k),
      τ (.upper d a, sUIndL) = τ (upperChild d a hdk 0, sUInd) ∧
      τ (.upper d a, sUIndR) = τ (upperChild d a hdk 1, sUInd) ∧
      ¬ (τ (upperChild d a hdk 0, sUInd) = true ∧ τ (upperChild d a hdk 1, sUInd) = true) ∧
      τ (.upper d a, sUInd) = (τ (upperChild d a hdk 0, sUInd) || τ (upperChild d a hdk 1, sUInd)) := by
    intro d a hdk
    have hL : τ (.upper d a, sUIndL) = τ (upperChild d a hdk 0, sUInd) := by
      have hc := hok (.upper d a, ⟨6, by decide⟩)
      dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
      exact ok_copy (hcf _) hc
    have hR : τ (.upper d a, sUIndR) = τ (upperChild d a hdk 1, sUInd) := by
      have hc := hok (.upper d a, ⟨7, by decide⟩)
      dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
      exact ok_copy (hcf _) hc
    have hD := by
      have hc := hok (.upper d a, ⟨8, by decide⟩)
      dsimp [walshHostedSys, walshLit] at hc; simp only [hdk, ↓reduceDIte] at hc
      exact ok_disj hc
    rw [hL, hR] at hD
    exact ⟨hL, hR, hD.1, hD.2⟩
  -- By induction on `d`: if `uInd root = false`, ALL `uInd (d, a) = false`;
  -- if `uInd root = true`, there is a UNIQUE `a* : Fin (2^d)` at each depth `d` with `uInd (d, a*) = true`!
  have huInd_unique : ∀ (d : Fin (k + 1)),
      (τ (root, sUInd) = false → ∀ a : Fin (2 ^ d.val), τ (.upper d a, sUInd) = false) ∧
      (τ (root, sUInd) = true → ∃! a : Fin (2 ^ d.val), τ (.upper d a, sUInd) = true) := by
    intro d; rcases d with ⟨dv, hdv⟩
    induction dv with
    | zero =>
      constructor
      · intro hf a
        have ha : a = ⟨0, by simp⟩ := Fin.ext (by have h0 : a.val < 1 := Nat.lt_of_lt_of_eq a.isLt (pow_zero 2); dsimp only; omega)
        subst ha; exact hf
      · intro ht
        exact ⟨⟨0, by simp⟩, ht, fun a _ => Fin.ext (by have h0 : a.val < 1 := Nat.lt_of_lt_of_eq a.isLt (pow_zero 2); dsimp only; omega)⟩
    | succ m ih =>
      have hm : m < k := by omega
      obtain ⟨ihF, ihT⟩ := ih (by omega)
      constructor
      · intro hf a
        let p : Fin (2 ^ m) := ⟨a.val / 2, by have ha := Nat.lt_of_lt_of_eq a.isLt (pow_succ 2 m); omega⟩
        have hpF := ihF hf p
        have hsp := (huSplit ⟨m, by omega⟩ p hm).2.2.2
        rw [hpF] at hsp
        have hmod : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
        rcases hmod with h0 | h1
        · have heq : upperChild ⟨m, by omega⟩ p hm 0 = .upper ⟨m + 1, hdv⟩ a := by
            dsimp [upperChild, p]; congr 1; apply Fin.ext; dsimp; omega
          rw [heq] at hsp; cases hx : τ (.upper ⟨m + 1, hdv⟩ a, sUInd) <;> simp_all
        · have heq : upperChild ⟨m, by omega⟩ p hm 1 = .upper ⟨m + 1, hdv⟩ a := by
            dsimp [upperChild, p]; congr 1; apply Fin.ext; dsimp; omega
          rw [heq] at hsp; cases hx : τ (.upper ⟨m + 1, hdv⟩ a, sUInd) <;> simp_all
      · intro ht
        obtain ⟨p, hpT, hpU⟩ := ihT ht
        obtain ⟨_, _, hdisj, hor⟩ := huSplit ⟨m, by omega⟩ p hm
        rw [hpT] at hor
        have hex : ∃ b : Fin 2, τ (upperChild ⟨m, by omega⟩ p hm b, sUInd) = true := by
          cases h0 : τ (upperChild ⟨m, by omega⟩ p hm 0, sUInd)
          · rw [h0] at hor; exact ⟨1, by simpa using hor.symm⟩
          · exact ⟨0, h0⟩
        obtain ⟨b, hbT⟩ := hex
        let aStar : Fin (2 ^ (⟨m + 1, hdv⟩ : Fin (k + 1)).val) :=
          ⟨2 * p.val + b.val, by have hp' : p.val < 2 ^ m := p.isLt; have := b.isLt; change 2 * p.val + b.val < 2 ^ (m + 1); rw [pow_succ]; omega⟩
        have haStar_eq : upperChild ⟨m, by omega⟩ p hm b = .upper ⟨m + 1, hdv⟩ aStar := rfl
        refine ⟨aStar, by simpa only [← haStar_eq] using hbT, fun a haT => ?_⟩
        let pa : Fin (2 ^ m) := ⟨a.val / 2, by have ha := Nat.lt_of_lt_of_eq a.isLt (pow_succ 2 m); omega⟩
        let ba : Fin 2 := ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
        have ha_eq : upperChild ⟨m, by omega⟩ pa hm ba = .upper ⟨m + 1, hdv⟩ a := by
          dsimp [upperChild, pa, ba]; congr 1; apply Fin.ext; dsimp; omega
        have hpaT : τ (.upper ⟨m, by omega⟩ pa, sUInd) = true := by
          have hsp := (huSplit ⟨m, by omega⟩ pa hm).2.2.2
          have haT' : τ (upperChild ⟨m, by omega⟩ pa hm ba, sUInd) = true := ha_eq.symm ▸ haT
          have hba01 : ba = 0 ∨ ba = 1 := by
            rcases Nat.eq_zero_or_pos ba.val with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by have := ba.isLt; omega))
          rcases hba01 with h0 | h1
          · rw [h0] at haT'; rw [hsp, haT']; rfl
          · rw [h1] at haT'; rw [hsp, haT']; simp
        have hpa_eq : pa = p := hpU pa hpaT
        subst hpa_eq
        have hba_eq : ba = b := by
          by_contra hne
          have haT' : τ (upperChild ⟨m, by omega⟩ pa hm ba, sUInd) = true := ha_eq.symm ▸ haT
          have hdisj := (huSplit ⟨m, by omega⟩ pa hm).2.2.1
          have hba01 : ba = 0 ∨ ba = 1 := by
            rcases Nat.eq_zero_or_pos ba.val with h0 | h1
            · exact Or.inl (Fin.ext h0)
            · exact Or.inr (Fin.ext (by have := ba.isLt; omega))
          rcases hba01 with h0 | h1 <;> fin_cases b
          · exact absurd h0 hne
          · rw [h0] at haT'; exact absurd ⟨haT', hbT⟩ hdisj
          · rw [h1] at haT'; exact absurd ⟨hbT, haT'⟩ hdisj
          · exact absurd h1 hne
        have hba_val : ba.val = b.val := congrArg Fin.val hba_eq
        exact Fin.ext (by dsimp [aStar]; have : a.val = 2 * (a.val / 2) + a.val % 2 := (Nat.div_add_mod a.val 2).symm; dsimp [pa, ba] at hba_val ⊢; omega)
  -- 4. When `uInd root = true`, let `j* : Fin (2^k)` be the unique active leaf; then:
  --    - `uInd (d, a) = true ↔ a.val = j*.val / 2^(k - d)`
  --    - `uRsum (d, 0) = true ↔ (revAddrOf j* d).val = 1`
  --    - `lPar (k, i) = true ↔ (∑ b, (revAddrOf i b * revAddrOf j* b).val) % 2 = 1`!
  have hactive_decode : τ (root, sUInd) = true →
      ∃ jStar : Fin (2 ^ k),
        (∀ j : Fin (2 ^ k), τ (.upper (Fin.last k) j, sUInd) = decide (j = jStar)) ∧
        (∀ i : Fin (2 ^ k), τ (.lower (Fin.last k) i, sLPar) =
          decide ((∑ b : Fin k, (revAddrOf i b * revAddrOf jStar b).val) % 2 = 1)) := by
    intro hrootT
    obtain ⟨jStar, hjStarT, hjStarU⟩ := (huInd_unique (Fin.last k)).2 hrootT
    -- First show `uInd (d, a) = true ↔ a.val = jStar.val / 2^(k - d)` by downward induction from `d = k`!
    have huInd_anc : ∀ (d : Fin (k + 1)) (a : Fin (2 ^ d.val)),
        τ (.upper d a, sUInd) = true ↔ a.val = jStar.val / 2 ^ (k - d.val) := by
      have hupper_eq : ∀ {d1 d2 : Fin (k + 1)} {a1 : Fin (2 ^ d1.val)} {a2 : Fin (2 ^ d2.val)},
          d1 = d2 → a1.val = a2.val → WalshEmbNode.upper d1 a1 = WalshEmbNode.upper d2 a2 := by
        intro d1 d2 a1 a2 hd ha; subst hd; congr 1; exact Fin.ext ha
      have hdown : ∀ (t : ℕ) (ht : t ≤ k) (a : Fin (2 ^ (k - t))),
          τ (.upper ⟨k - t, by omega⟩ a, sUInd) = true ↔ a.val = jStar.val / 2 ^ t := by
        intro t; induction t with
        | zero =>
          intro _ a
          have h1 : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
          constructor
          · intro ha
            have : (⟨a.val, Nat.lt_of_lt_of_eq a.isLt (by simp)⟩ : Fin (2 ^ k)) = jStar :=
              hjStarU _ (by convert ha using 2; exact Prod.ext (hupper_eq h1.symm rfl) rfl)
            simpa using congrArg Fin.val this
          · intro heq
            have ha_eq : (⟨a.val, Nat.lt_of_lt_of_eq a.isLt (by simp)⟩ : Fin (2 ^ k)) = jStar := Fin.ext (by simpa using heq)
            convert hjStarT using 2; exact Prod.ext (hupper_eq h1 (congrArg Fin.val ha_eq)) rfl
        | succ m ih =>
          intro hmk a
          have hdk : k - (m + 1) < k := by omega
          have hstep_eq : k - (m + 1) + 1 = k - m := by omega
          have hsp := (huSplit ⟨k - (m + 1), by omega⟩ a hdk).2.2.2
          have h2a0 : 2 * a.val < 2 ^ (k - m) :=
            Nat.lt_of_lt_of_eq (show 2 * a.val < 2 ^ (k - (m + 1)) * 2 by have := a.isLt; omega) (by rw [← pow_succ, hstep_eq])
          have h2a1 : 2 * a.val + 1 < 2 ^ (k - m) :=
            Nat.lt_of_lt_of_eq (show 2 * a.val + 1 < 2 ^ (k - (m + 1)) * 2 by have := a.isLt; omega) (by rw [← pow_succ, hstep_eq])
          have hih0 := ih (by omega) ⟨2 * a.val, h2a0⟩
          have hih1 := ih (by omega) ⟨2 * a.val + 1, h2a1⟩
          have hc0 : upperChild ⟨k - (m + 1), by omega⟩ a hdk 0 =
              .upper ⟨k - m, by omega⟩ ⟨2 * a.val, h2a0⟩ :=
            hupper_eq (Fin.ext hstep_eq) rfl
          have hc1 : upperChild ⟨k - (m + 1), by omega⟩ a hdk 1 =
              .upper ⟨k - m, by omega⟩ ⟨2 * a.val + 1, h2a1⟩ :=
            hupper_eq (Fin.ext hstep_eq) rfl
          rw [hc0, hc1] at hsp
          rw [hsp, Bool.or_eq_true, hih0, hih1]
          have hdiv2 : jStar.val / 2 ^ (m + 1) = (jStar.val / 2 ^ m) / 2 := by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          rw [hdiv2]; dsimp; omega
      intro d a
      have := hdown (k - d.val) (by omega) ⟨a.val, by rw [Nat.sub_sub_self (Nat.le_of_lt_succ d.isLt)]; exact a.isLt⟩
      have hdeq : (⟨k - (k - d.val), by omega⟩ : Fin (k + 1)) = d := Fin.ext (by dsimp; have := d.isLt; omega)
      rwa [hupper_eq hdeq rfl] at this
    -- Next show `uRsum (d, a) = true ↔ a.val ≤ jStar.val / 2^(k - d) ∧ (revAddrOf jStar d).val = 1`!
    have huRsum : ∀ (d : Fin k) (a : Fin (2 ^ d.val)),
        τ (.upper d.castSucc a, sURsum) = true ↔
          a.val ≤ jStar.val / 2 ^ (k - d.val) ∧ (revAddrOf jStar d).val = 1 := by
      intro d
      have hrev : ∀ (m : ℕ) (hm : m < 2 ^ d.val),
          let a : Fin (2 ^ d.val) := ⟨2 ^ d.val - 1 - m, by omega⟩
          τ (.upper d.castSucc a, sURsum) = true ↔
            a.val ≤ jStar.val / 2 ^ (k - d.val) ∧ (revAddrOf jStar d).val = 1 := by
        intro m; induction m with
        | zero =>
          intro hm a
          have hnot : ¬ (a.val + 1 < 2 ^ d.val) := by dsimp [a]; omega
          have hc := hok (.upper d.castSucc a, ⟨10, by decide⟩)
          have hdk : d.castSucc.val < k := d.isLt
          dsimp [walshHostedSys, walshLit, NC] at hc
          simp only [d.isLt, hnot, ↓reduceDIte, ↓reduceIte] at hc
          have heq := ok_copy (hcf _) hc
          have hR := (huSplit d.castSucc a hdk).2.1
          rw [heq, hR]; dsimp only [upperChild]; rw [huInd_anc]
          have hmax : jStar.val / 2 ^ (k - d.val) ≤ 2 ^ d.val - 1 := by
            have hj : jStar.val < 2 ^ k := jStar.isLt
            have hp : 2 ^ k = 2 ^ d.val * 2 ^ (k - d.val) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt d.isLt)]
            rw [hp] at hj
            have : jStar.val / 2 ^ (k - d.val) < 2 ^ d.val := Nat.div_lt_of_lt_mul (by linarith)
            omega
          have hdiv : jStar.val / 2 ^ (k - (d.val + 1)) = 2 * (jStar.val / 2 ^ (k - d.val)) + (revAddrOf jStar d).val := by
            rw [revAddrOf_bit]
            have hp : 2 ^ (k - d.val) = 2 ^ (k - 1 - d.val) * 2 := by
              rw [← pow_succ]; congr 1; omega
            have hsub : k - (d.val + 1) = k - 1 - d.val := by omega
            rw [hsub, hp, ← Nat.div_div_eq_div_mul]
            exact (Nat.div_add_mod _ 2).symm
          have hbit_lt : (revAddrOf jStar d).val < 2 := (revAddrOf jStar d).val_lt
          dsimp [upperChild, a] at hmax ⊢
          omega
        | succ m ih =>
          intro hm a
          have ha_lt : a.val + 1 < 2 ^ d.val := by dsimp [a]; omega
          have hdk : d.castSucc.val < k := d.isLt
          have hc9 := hok (.upper d.castSucc a, ⟨9, by decide⟩)
          dsimp [walshHostedSys, walshLit, NC] at hc9; simp only [d.isLt, ha_lt, ↓reduceDIte] at hc9
          have hN := ok_copy (hcf _) hc9
          have hc10 := hok (.upper d.castSucc a, ⟨10, by decide⟩)
          dsimp [walshHostedSys, walshLit, NC] at hc10; simp only [d.isLt, ha_lt, ↓reduceDIte, ↓reduceIte] at hc10
          have hD := (ok_disj hc10).2
          have hR := (huSplit d.castSucc a hdk).2.1
          have hnext_eq : (⟨a.val + 1, ha_lt⟩ : Fin (2 ^ d.val)) = ⟨2 ^ d.val - 1 - m, by omega⟩ :=
            Fin.ext (by dsimp [a]; omega)
          have hih : τ (.upper d.castSucc ⟨2 ^ d.val - 1 - m, by dsimp only [Fin.val_castSucc]; omega⟩, sURsum) = true ↔
              (2 ^ d.val - 1 - m) ≤ jStar.val / 2 ^ (k - d.val) ∧ (revAddrOf jStar d).val = 1 := ih (by omega)
          rw [hD, Bool.or_eq_true, hR, hN, hnext_eq]; dsimp only [upperChild]; rw [huInd_anc, hih]
          have hdiv : jStar.val / 2 ^ (k - (d.val + 1)) = 2 * (jStar.val / 2 ^ (k - d.val)) + (revAddrOf jStar d).val := by
            rw [revAddrOf_bit]
            have hp : 2 ^ (k - d.val) = 2 ^ (k - 1 - d.val) * 2 := by rw [← pow_succ]; congr 1; omega
            have hsub : k - (d.val + 1) = k - 1 - d.val := by omega
            rw [hsub, hp, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
          have hbit_lt : (revAddrOf jStar d).val < 2 := (revAddrOf jStar d).val_lt
          dsimp [upperChild, a]
          omega
      intro a
      have := hrev (2 ^ d.val - 1 - a.val) (by have := a.isLt; omega)
      have ha_eq : (⟨2 ^ d.val - 1 - (2 ^ d.val - 1 - a.val), by have := a.isLt; omega⟩ : Fin (2 ^ d.val)) = a :=
        Fin.ext (by dsimp; have := a.isLt; omega)
      rw [ha_eq] at this; exact this
    -- Propagate `bit(d)` through `archUp d` → `archLow d` → `lower d a`!
    have hlBit : ∀ (d : Fin k) (a : Fin (2 ^ d.val)),
        τ (.lower d.castSucc a, sLBit) = decide ((revAddrOf jStar d).val = 1) := by
      intro d
      have harch : τ (.archLow d, sABit) = decide ((revAddrOf jStar d).val = 1) := by
        have h1 : τ (.archLow d, sABit) = τ (.archUp d, sABit) :=
          ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, NC] using hok (.archLow d, ⟨1, by decide⟩))
        have h2 : τ (.archUp d, sABit) = τ (.upper d.castSucc ⟨0, Nat.two_pow_pos _⟩, sURsum) :=
          ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, NC] using hok (.archUp d, ⟨1, by decide⟩))
        rw [h1, h2]
        have hiff := huRsum d ⟨0, Nat.two_pow_pos _⟩
        simp only [Nat.zero_le, true_and] at hiff
        by_cases h : (revAddrOf jStar d).val = 1
        · rw [hiff.2 h]; simp [h]
        · have hf : τ (.upper d.castSucc ⟨0, Nat.two_pow_pos _⟩, sURsum) = false :=
            Bool.eq_false_iff.2 fun ht => h (hiff.1 ht)
          rw [hf]; simp [h]
      intro a; rcases a with ⟨av, hav⟩
      induction av with
      | zero =>
        have hc := hok (.lower d.castSucc ⟨0, hav⟩, ⟨2, by decide⟩)
        dsimp [walshHostedSys, walshLit, NC] at hc; simp only [d.isLt, ↓reduceDIte] at hc
        exact (ok_copy (hcf _) hc).trans harch
      | succ m ih =>
        have hc := hok (.lower d.castSucc ⟨m + 1, hav⟩, ⟨2, by decide⟩)
        have hm0 : 0 < m + 1 := Nat.succ_pos m
        dsimp [walshHostedSys, walshLit, NC] at hc; simp only [d.isLt, ↓reduceDIte] at hc
        exact (ok_copy (hcf _) hc).trans (ih (by omega))
    -- Now induct on `d : Fin (k + 1)` to prove `lPar (d, a)` equals the prefix dot-product parity!
    have hlPar : ∀ (d : Fin (k + 1)) (a : Fin (2 ^ d.val)),
        τ (.lower d a, sLPar) =
          decide ((∑ t : Fin d.val,
            (((a.val / 2 ^ (d.val - 1 - t.val)) % 2) * (revAddrOf jStar ⟨t.val, by have ht : t.val < d.val := t.isLt; have hd : d.val < k + 1 := d.isLt; change t.val < k; omega⟩).val)) % 2 = 1) := by
      intro d; rcases d with ⟨dv, hdv⟩
      induction dv with
      | zero =>
        intro a
        have hc := hok (.lower ⟨0, hdv⟩ a, ⟨1, by decide⟩)
        have hdk : (0 : ℕ) < k := by omega
        dsimp [walshHostedSys, walshLit, NC] at hc; simp only [hdk, ↓reduceDIte] at hc
        have h0 := ok_copy (hcf _) hc
        change τ (.lower ⟨0, hdv⟩ a, sLPar) = τ (.lower ⟨0, hdv⟩ a, sCF) at h0
        rw [h0, hcf]; simp
      | succ m ih =>
        intro a
        have hm : m < k := by omega
        let p : Fin (2 ^ m) := ⟨a.val / 2, by have ha := Nat.lt_of_lt_of_eq a.isLt (pow_succ 2 m); omega⟩
        have hih := ih (by omega) p
        -- Compute `lParXor` at parent `(.lower ⟨m, _⟩ p)`!
        have hpXor : τ (.lower ⟨m, by omega⟩ p, sLParXor) =
            xor (τ (.lower ⟨m, by omega⟩ p, sLPar)) (τ (.lower ⟨m, by omega⟩ p, sLBit)) := by
          have hm0 := hok (.lower ⟨m, by omega⟩ p, ⟨3, by decide⟩)
          have hm1 := hok (.lower ⟨m, by omega⟩ p, ⟨4, by decide⟩)
          have hm2 := hok (.lower ⟨m, by omega⟩ p, ⟨5, by decide⟩)
          have hm3 := hok (.lower ⟨m, by omega⟩ p, ⟨6, by decide⟩)
          have hd7 := hok (.lower ⟨m, by omega⟩ p, ⟨7, by decide⟩)
          dsimp [walshHostedSys, walshLit, NC] at hm0 hm1 hm2 hm3 hd7
          simp only [hm, ↓reduceDIte] at hm0 hm1 hm2 hm3 hd7
          obtain ⟨_, h1, h2, _⟩ := ok_minterm hm0 hm1 hm2 hm3
          have hdisj := (ok_disj hd7).2
          rw [hdisj, h1, h2]
          cases h1' : τ (.lower ⟨m, by omega⟩ p, sLPar) <;> cases h2' : τ (.lower ⟨m, by omega⟩ p, sLBit) <;> simp_all
        have hstep : τ (.lower ⟨m + 1, hdv⟩ a, sLPar) =
            if a.val % 2 = 0 then τ (.lower ⟨m, by omega⟩ p, sLPar)
            else τ (.lower ⟨m, by omega⟩ p, sLParXor) := by
          have hc := hok (.lower ⟨m + 1, hdv⟩ a, ⟨1, by decide⟩)
          dsimp [walshHostedSys, walshLit] at hc
          by_cases hdk : m + 1 < k
          · simp only [hdk, ↓reduceDIte] at hc
            split_ifs at hc ⊢ <;> exact ok_copy (hcf _) hc
          · simp only [hdk, ↓reduceDIte] at hc
            split_ifs at hc ⊢ <;> exact ok_copy (hcf _) hc
        have hmb : τ (.lower ⟨m, by omega⟩ p, sLBit) = decide ((revAddrOf jStar ⟨m, hm⟩).val = 1) := hlBit ⟨m, hm⟩ p
        rw [hstep, hpXor, hih, hmb]
        -- Simplify the sum over `Fin (m + 1)` by splitting off `Fin.last m`!
        rw [Fin.sum_univ_castSucc]
        have hcast : ∑ t : Fin m, (a.val / 2 ^ (m + 1 - 1 - t.castSucc.val) % 2) *
              (revAddrOf jStar ⟨t.castSucc.val, by change t.castSucc.val < k; have := t.isLt; simp only [Fin.val_castSucc]; omega⟩).val =
            ∑ t : Fin m, (p.val / 2 ^ (m - 1 - t.val) % 2) *
              (revAddrOf jStar ⟨t.val, by change t.val < k; have := t.isLt; omega⟩).val := by
          refine Finset.sum_congr rfl fun t _ => ?_
          congr 2
          have hsub : m - t.val = (m - 1 - t.val) + 1 := by omega
          have hdiv : ∀ n : ℕ, n / 2 ^ (m - t.val) = (n / 2) / 2 ^ (m - 1 - t.val) := fun n => by
            rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
          exact hdiv a.val
        rw [hcast]
        simp only [Fin.val_last, show m + 1 - 1 - m = 0 by omega, pow_zero, Nat.div_one]
        set S := ∑ t : Fin m, (p.val / 2 ^ (m - 1 - t.val) % 2) * (revAddrOf jStar ⟨t.val, by change t.val < k; have := t.isLt; omega⟩).val
        have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
        have hb2 : (revAddrOf jStar ⟨m, hm⟩).val = 0 ∨ (revAddrOf jStar ⟨m, hm⟩).val = 1 := by
          have := (revAddrOf jStar ⟨m, hm⟩).val_lt; omega
        have hS2 : S % 2 = 0 ∨ S % 2 = 1 := Nat.mod_two_eq_zero_or_one S
        rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;> rcases hS2 with hS | hS <;>
          simp [ha, hb, hS] <;> omega
    refine ⟨jStar, fun j => ?_, fun i => ?_⟩
    · cases hx : τ (.upper (Fin.last k) j, sUInd)
      · symm; simp only [decide_eq_false_iff_not]; rintro rfl; rw [hjStarT] at hx; cases hx
      · symm; simp only [decide_eq_true_iff]; exact hjStarU j hx
    · rw [hlPar (Fin.last k) i]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbi : (revAddrOf i b).val = (i.val / 2 ^ (k - 1 - b.val)) % 2 := revAddrOf_bit i b
      have hmul : (revAddrOf i b * revAddrOf jStar b).val = (revAddrOf i b).val * (revAddrOf jStar b).val := by
        have h1 := (revAddrOf i b).val_lt; have h2 := (revAddrOf jStar b).val_lt
        rw [ZMod.val_mul, Nat.mod_eq_of_lt (by nlinarith)]
      rw [hmul, hbi]; rfl
  -- 5. Now decode every leaf `i : Fin (2 ^ k)` (both upper & lower minterms + copies)!
  let uLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .upper (Fin.last k) i
  let lLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .lower (Fin.last k) i
  let lastIdx : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
  have huLeaf_min : ∀ i : Fin (2 ^ k),
      τ (uLeaf i, sMX3) = (τ (uLeaf i, sUInd) && τ (root, sUTX)) ∧
      τ (uLeaf i, sMYp3) = (τ (uLeaf i, sUInd) && τ (root, sUTYp)) ∧
      τ (uLeaf i, sMYn3) = (τ (uLeaf i, sUInd) && τ (root, sUTYn)) := by
    intro i
    have hnot : ¬ ((Fin.last k).val < k) := by simp
    have ht := huTags (Fin.last k) i
    have hX := (ok_minterm
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨4, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨5, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨6, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨7, by decide⟩))).2.2.2
    have hYp := (ok_minterm
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨8, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨9, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨10, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨11, by decide⟩))).2.2.2
    have hYn := (ok_minterm
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨12, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨13, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨14, by decide⟩))
      (by simpa [walshHostedSys, walshLit, uLeaf, hnot] using hok (uLeaf i, ⟨15, by decide⟩))).2.2.2
    rw [ht.1] at hX; rw [ht.2.1] at hYp; rw [ht.2.2] at hYn
    exact ⟨hX, hYp, hYn⟩
  have hlLeaf_dec : ∀ i : Fin (2 ^ k),
      τ (lLeaf i, sLTX) = τ (root, sUTX) ∧
      τ (lLeaf i, sLTYp) = τ (root, sUTYp) ∧
      τ (lLeaf i, sLTYn) = τ (root, sUTYn) ∧
      τ (lLeaf i, sLX) = τ (uLeaf i, sMX3) ∧
      τ (lLeaf i, sLYp) = τ (uLeaf i, sMYp3) ∧
      τ (lLeaf i, sLYn) = τ (uLeaf i, sMYn3) ∧
      τ (lLeaf i, sMPN1) = (τ (root, sUTX) && !τ (lLeaf i, sLPar)) ∧
      τ (lLeaf i, sMPN3) = (τ (root, sUTX) && τ (lLeaf i, sLPar)) ∧
      τ (lLeaf i, sLQ) = ((τ (root, sUTYp) && !τ (lLeaf i, sLPar)) || (τ (root, sUTYn) && τ (lLeaf i, sLPar))) ∧
      τ (lLeaf i, sLT) = ((τ (root, sUTYp) && τ (lLeaf i, sLPar)) || (τ (root, sUTYn) && !τ (lLeaf i, sLPar))) ∧
      ¬ (τ (lLeaf i, sLYp) = true ∧ τ (lLeaf i, sMPN3) = true) ∧
      τ (lLeaf i, sLLeafLHS) = (τ (lLeaf i, sLYp) || τ (lLeaf i, sMPN3)) ∧
      ¬ (τ (lLeaf i, sLYn) = true ∧ τ (lLeaf i, sMPN1) = true) ∧
      τ (lLeaf i, sLLeafRHS) = (τ (lLeaf i, sLYn) || τ (lLeaf i, sMPN1)) := by
    intro i
    have hnot : ¬ ((Fin.last k).val < k) := by simp
    have ht := huTags (Fin.last k) i
    have hTX : τ (lLeaf i, sLTX) = τ (root, sUTX) :=
      (ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨2, by decide⟩))).trans ht.1
    have hTYp : τ (lLeaf i, sLTYp) = τ (root, sUTYp) :=
      (ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨3, by decide⟩))).trans ht.2.1
    have hTYn : τ (lLeaf i, sLTYn) = τ (root, sUTYn) :=
      (ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨4, by decide⟩))).trans ht.2.2
    have hX : τ (lLeaf i, sLX) = τ (uLeaf i, sMX3) :=
      ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨5, by decide⟩))
    have hYp : τ (lLeaf i, sLYp) = τ (uLeaf i, sMYp3) :=
      ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨6, by decide⟩))
    have hYn : τ (lLeaf i, sLYn) = τ (uLeaf i, sMYn3) :=
      ok_copy (hcf _) (by simpa [walshHostedSys, walshLit, lLeaf, uLeaf, hnot] using hok (lLeaf i, ⟨7, by decide⟩))
    have hPN := ok_minterm
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨9, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨10, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨11, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨12, by decide⟩))
    have hQTp := ok_minterm
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨13, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨14, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨15, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨16, by decide⟩))
    have hQTn := ok_minterm
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨17, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨18, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨19, by decide⟩))
      (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨20, by decide⟩))
    have hQ := (ok_disj (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨21, by decide⟩))).2
    have hT := (ok_disj (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨22, by decide⟩))).2
    have hLHS := ok_disj (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨23, by decide⟩))
    have hRHS := ok_disj (by simpa [walshHostedSys, walshLit, lLeaf, hnot] using hok (lLeaf i, ⟨24, by decide⟩))
    rw [hQTp.2.1, hQTn.2.2.2, hTYp, hTYn] at hQ
    rw [hQTp.2.2.2, hQTn.2.1, hTYp, hTYn] at hT
    rw [hTX] at hPN
    exact ⟨hTX, hTYp, hTYn, hX, hYp, hYn, hPN.2.1, hPN.2.2.2, hQ, hT, hLHS.1, hLHS.2, hRHS.1, hRHS.2⟩
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i hi1 hi2 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hlLeaf_dec i
    exact ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.1⟩
  · -- Pointwise `P_i - N_i = ∑_j W(i, j) * X_j`
    have h := hlLeaf_dec i
    rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
    cases htX : τ (root, sUTX)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sub_self]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      rw [(huLeaf_min j).1, htX]; simp
    · have hrootT : τ (root, sUInd) = true := by rw [hroot_ind.2, htX]; rfl
      obtain ⟨jStar, hjInd, hjPar⟩ := hactive_decode hrootT
      rw [hjPar i]
      have hsum : ∑ j : Fin (2 ^ k), (W (addrOf i) (addrOf j) : ℝ) *
          (if τ (uLeaf j, sMX3) = true then (1 : ℝ) else 0) = (W (addrOf i) (addrOf jStar) : ℝ) := by
        rw [Finset.sum_eq_single jStar]
        · rw [(huLeaf_min jStar).1, hjInd jStar, htX]; simp
        · intro j _ hne; rw [(huLeaf_min j).1, hjInd j, htX]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ jStar) h
      rw [hsum, W_eq_of_parity]
      by_cases hp : (∑ b : Fin k, (revAddrOf i b * revAddrOf jStar b).val) % 2 = 1 <;>
        simp [hp]
  · -- Pointwise `Q_i - T_i = ∑_j W(i, j) * (Ypos_j - Yneg_j)`
    have h := hlLeaf_dec i
    rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1]
    cases hYp : τ (root, sUTYp) <;> cases hYn : τ (root, sUTYn)
    · simp only [Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte, sub_self]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      rw [(huLeaf_min j).2.1, (huLeaf_min j).2.2, hYp, hYn]; simp
    · have hrootT : τ (root, sUInd) = true := by rw [hroot_ind.2, hroot_ty.2, hYn]; simp
      obtain ⟨jStar, hjInd, hjPar⟩ := hactive_decode hrootT
      rw [hjPar i]
      have hsum : ∑ j : Fin (2 ^ k), (W (addrOf i) (addrOf j) : ℝ) *
          ((if τ (uLeaf j, sMYp3) = true then (1 : ℝ) else 0) -
           (if τ (uLeaf j, sMYn3) = true then (1 : ℝ) else 0)) = -(W (addrOf i) (addrOf jStar) : ℝ) := by
        rw [Finset.sum_eq_single jStar]
        · rw [(huLeaf_min jStar).2.1, (huLeaf_min jStar).2.2, hjInd jStar, hYp, hYn]; simp
        · intro j _ hne; rw [(huLeaf_min j).2.1, (huLeaf_min j).2.2, hjInd j, hYp, hYn]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ jStar) h
      rw [hsum, W_eq_of_parity]
      by_cases hp : (∑ b : Fin k, (revAddrOf i b * revAddrOf jStar b).val) % 2 = 1 <;>
        simp [hp]
    · have hrootT : τ (root, sUInd) = true := by rw [hroot_ind.2, hroot_ty.2, hYp]; simp
      obtain ⟨jStar, hjInd, hjPar⟩ := hactive_decode hrootT
      rw [hjPar i]
      have hsum : ∑ j : Fin (2 ^ k), (W (addrOf i) (addrOf j) : ℝ) *
          ((if τ (uLeaf j, sMYp3) = true then (1 : ℝ) else 0) -
           (if τ (uLeaf j, sMYn3) = true then (1 : ℝ) else 0)) = (W (addrOf i) (addrOf jStar) : ℝ) := by
        rw [Finset.sum_eq_single jStar]
        · rw [(huLeaf_min jStar).2.1, (huLeaf_min jStar).2.2, hjInd jStar, hYp, hYn]; simp
        · intro j _ hne; rw [(huLeaf_min j).2.1, (huLeaf_min j).2.2, hjInd j, hYp, hYn]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ jStar) h
      rw [hsum, W_eq_of_parity]
      by_cases hp : (∑ b : Fin k, (revAddrOf i b * revAddrOf jStar b).val) % 2 = 1 <;>
        simp [hp]
    · exact absurd ⟨hYp, hYn⟩ hroot_ty.1
  · -- Shifted leaf disjointness (`1 ≤ i ≤ 2^k - 3`)
    have h1 : 1 ≤ i ∧ i + 2 ≤ 2 ^ k - 1 := ⟨hi1, by omega⟩
    have h2 : 1 ≤ i ∧ i ≤ 2 ^ k - 2 := ⟨hi1, by omega⟩
    have hc25 := hok (lLeaf ⟨i, by omega⟩, ⟨25, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC, lLeaf] at hc25
    simp only [Nat.lt_irrefl, h1, and_self, ↓reduceDIte] at hc25
    have hnext : τ (lLeaf ⟨i, by omega⟩, sLNextX) = τ (lLeaf ⟨i + 1, by omega⟩, sLX) :=
      ok_copy (hcf _) hc25
    rw [(hlLeaf_dec ⟨i + 1, by omega⟩).2.2.2.1] at hnext
    have hc26 := hok (lLeaf ⟨i, by omega⟩, ⟨26, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC, lLeaf] at hc26
    simp only [Nat.lt_irrefl, h2, and_self, ↓reduceDIte, ↓reduceIte] at hc26
    have hd := ok_disj hc26
    rw [hnext] at hd; exact hd
  · -- Top shift disjointness (`i = 2^k - 2`)
    have h1 : ¬ (1 ≤ 2 ^ k - 2 ∧ (2 ^ k - 2) + 2 ≤ 2 ^ k - 1) := by omega
    have h2 : 1 ≤ 2 ^ k - 2 ∧ 2 ^ k - 2 ≤ 2 ^ k - 2 := ⟨by omega, le_rfl⟩
    have hc8 := hok (lLeaf lastIdx, ⟨8, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC, lLeaf, lastIdx] at hc8
    simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte] at hc8
    have hlh0 : τ (lLeaf lastIdx, sLH0) = τ (uLeaf lastIdx, sUH0) := ok_copy (hcf _) hc8
    have hc25 := hok (lLeaf ⟨2 ^ k - 2, by omega⟩, ⟨25, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC, lLeaf] at hc25
    simp only [Nat.lt_irrefl, h1, ↓reduceDIte] at hc25
    have hnext : τ (lLeaf ⟨2 ^ k - 2, by omega⟩, sLNextX) = τ (lLeaf lastIdx, sLH0) := by
      have hcopy := ok_copy (hcf _) hc25
      convert hcopy using 2
      exact Prod.ext (by dsimp [lLeaf, lastIdx]; congr 1; exact Fin.ext (by dsimp; omega)) rfl
    rw [hlh0] at hnext
    have hc26 := hok (lLeaf ⟨2 ^ k - 2, by omega⟩, ⟨26, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC, lLeaf] at hc26
    simp only [Nat.lt_irrefl, h2, and_self, ↓reduceDIte, ↓reduceIte] at hc26
    have hd := ok_disj hc26
    rw [hnext] at hd; exact hd
  · -- Doubling start: `dIn 0 = uH0`
    have hc := hok (.doub ⟨0, by omega⟩, ⟨1, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC] at hc
    exact ok_copy (hcf _) hc
  · -- Doubling step: `dOut s = dIn s ⊔ dCopy s`
    intro s
    exact ok_disj (by simpa [walshHostedSys, walshLit, NC] using hok (.doub s, ⟨2, by decide⟩))
  · -- Doubling chain link: `dIn (s + 1) = dOut s`
    intro s hs
    have hc := hok (.doub ⟨s + 1, hs⟩, ⟨1, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC] at hc
    exact ok_copy (hcf _) hc
  · -- Doubling top pin: `dOut (k - 1) = true`
    have hc := hok (.doub ⟨k - 1, by omega⟩, ⟨3, by decide⟩)
    dsimp [walshHostedSys, walshLit, NC] at hc; simp only [↓reduceIte] at hc
    exact ok_constT hc

/-- **Soundness of `localGraph (walshHostedSys k hk)`**:
for EVERY `k ≥ 2` (`r = 2 ^ k ≥ 4`), EVERY weight-`3` fractional coloring `f` forces
`eventMass f.w {(lAnchor v₀, 0)} {(lRow (inl (v₀, sMX3)) false, 1)} = 1 / r ^ (r - 1)`! -/
theorem walshLocal_sound (k : ℕ) (hk : 2 ≤ k)
    (f : FracColoring (localGraph (walshHostedSys k hk))) (hf : f.weight = 3) :
    let v₀ : WalshEmbNode k := .upper (Fin.last k) ⟨1, by
      have : 4 ≤ 2 ^ k := by calc 4 = 2 ^ 2 := by norm_num
                                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      change 1 < 2 ^ k; omega⟩
    eventMass f.w {(lAnchor v₀, 0)} {(lRow (Sum.inl (v₀, sMX3)) false, 1)} =
      1 / ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k - 1) := by
  intro v₀
  have hr4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨Ω, _, p, σ, hmeets, hprob⟩ := localGraph_sound (walshHostedSys k hk) (walshMacroGraph_connected k) v₀ f hf
  let pr (w : WW k) : ℝ := ∑ o ∈ Finset.univ.filter (fun o => σ o w = true), p o
  have hpr_eq : ∀ w : WW k, pr w = ∑ o : Ω, p o * (if σ o w = true then (1 : ℝ) else 0) := fun w => by
    dsimp [pr]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun o _ => by split_ifs <;> ring
  have hpr_disj : ∀ (x y z : WW k),
      (∀ o, p o ≠ 0 → ¬ (σ o x = true ∧ σ o y = true) ∧ σ o z = (σ o x || σ o y)) →
      pr x + pr y = pr z := by
    intro x y z hxyz
    rw [hpr_eq, hpr_eq, hpr_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hpo : p o = 0
    · simp [hpo]
    · obtain ⟨hdisj, hor⟩ := hxyz o hpo
      rw [hor]; cases hx : σ o x <;> cases hy : σ o y <;> simp_all
  let uLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .upper (Fin.last k) i
  let lLeaf (i : Fin (2 ^ k)) : WalshEmbNode k := .lower (Fin.last k) i
  let lastIdx : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
  let eAddr : Fin (2 ^ k) ≃ Addr k := Equiv.ofBijective (@addrOf k) (addrOf_bijective k)
  let toFin (a : Addr k) : Fin (2 ^ k) := eAddr.symm a
  have htoFin_addr : ∀ j : Fin (2 ^ k), toFin (addrOf j) = j := fun j => eAddr.symm_apply_apply j
  have hpr_copy : ∀ (x y : WW k), (∀ o, p o ≠ 0 → σ o x = σ o y) → pr x = pr y := by
    intro x y hxy
    rw [hpr_eq, hpr_eq]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases hpo : p o = 0
    · simp [hpo]
    · rw [hxy o hpo]
  -- Construct `S : StructuredWalshSol k`!
  let S : StructuredWalshSol k := {
    X := fun a => pr (uLeaf (toFin a), sMX3)
    Y_pos := fun a => pr (uLeaf (toFin a), sMYp3)
    Y_neg := fun a => pr (uLeaf (toFin a), sMYn3)
    P := fun a => pr (lLeaf (toFin a), sMPN1)
    N := fun a => pr (lLeaf (toFin a), sMPN3)
    T := fun a => pr (lLeaf (toFin a), sLT)
    Q := fun a => pr (lLeaf (toFin a), sLQ)
    h_r1 := pr (uLeaf lastIdx, sUH0)
    h_r := pr (.doub ⟨k - 1, by omega⟩, sDOut)
    leaf_eq := fun a => by
      let i := toFin a
      have h1 : pr (lLeaf i, sLYp) + pr (lLeaf i, sMPN3) = pr (lLeaf i, sLLeafLHS) :=
        hpr_disj _ _ _ fun o hpo => by
          have hd := (walshOk_decode k hk (hmeets.ok o hpo)).1 i
          exact ⟨hd.1, hd.2.1⟩
      have h2 : pr (lLeaf i, sLYn) + pr (lLeaf i, sMPN1) = pr (lLeaf i, sLLeafRHS) :=
        hpr_disj _ _ _ fun o hpo => by
          have hd := (walshOk_decode k hk (hmeets.ok o hpo)).1 i
          exact ⟨hd.2.2.1, hd.2.2.2.1⟩
      have hYp : pr (lLeaf i, sLYp) = pr (uLeaf i, sMYp3) :=
        hpr_copy _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).1 i |>.2.2.2.2.1
      have hYn : pr (lLeaf i, sLYn) = pr (uLeaf i, sMYn3) :=
        hpr_copy _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).1 i |>.2.2.2.2.2.1
      have heq : pr (lLeaf i, sLLeafLHS) = pr (lLeaf i, sLLeafRHS) := by
        simpa [walshHostedSys, walshEqn, lLeaf, pr] using hmeets.count (lLeaf i, ⟨0, by decide⟩)
      dsimp only [i] at h1 h2 hYp hYn heq ⊢
      linarith
    walsh_PN := fun a => by
      let i := toFin a
      have hai : addrOf i = a := eAddr.apply_symm_apply a
      rw [hpr_eq, hpr_eq, ← Finset.sum_sub_distrib]
      have hstep : ∑ o : Ω, (p o * (if σ o (lLeaf i, sMPN1) = true then (1 : ℝ) else 0) -
          p o * (if σ o (lLeaf i, sMPN3) = true then (1 : ℝ) else 0)) =
        ∑ o : Ω, ∑ j : Fin (2 ^ k), p o * ((W (addrOf i) (addrOf j) : ℝ) *
          (if σ o (uLeaf j, sMX3) = true then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases hpo : p o = 0
        · simp [hpo]
        · have hd := (walshOk_decode k hk (hmeets.ok o hpo)).2.1 i
          rw [← mul_sub, hd, Finset.mul_sum]
      rw [hstep, Finset.sum_comm]
      refine (Fintype.sum_equiv eAddr
        (fun j : Fin (2 ^ k) => ∑ o : Ω, p o * ((W (addrOf i) (addrOf j) : ℝ) * (if σ o (uLeaf j, sMX3) = true then (1 : ℝ) else 0)))
        (fun b : Addr k => (W a b : ℝ) * pr (uLeaf (toFin b), sMX3))
        (fun j => by
          rw [hai, hpr_eq, Finset.mul_sum]
          have hjb : toFin (eAddr j) = j := eAddr.symm_apply_apply j
          have hej : eAddr j = addrOf j := rfl
          rw [hjb, hej]; refine Finset.sum_congr rfl fun o _ => by ring))
    walsh_QT := fun a => by
      let i := toFin a
      have hai : addrOf i = a := eAddr.apply_symm_apply a
      rw [hpr_eq, hpr_eq, ← Finset.sum_sub_distrib]
      have hstep : ∑ o : Ω, (p o * (if σ o (lLeaf i, sLQ) = true then (1 : ℝ) else 0) -
          p o * (if σ o (lLeaf i, sLT) = true then (1 : ℝ) else 0)) =
        ∑ o : Ω, ∑ j : Fin (2 ^ k), p o * ((W (addrOf i) (addrOf j) : ℝ) *
          ((if σ o (uLeaf j, sMYp3) = true then (1 : ℝ) else 0) -
           (if σ o (uLeaf j, sMYn3) = true then (1 : ℝ) else 0))) := by
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases hpo : p o = 0
        · simp [hpo]
        · have hd := (walshOk_decode k hk (hmeets.ok o hpo)).2.2.1 i
          rw [← mul_sub, hd, Finset.mul_sum]
      rw [hstep, Finset.sum_comm]
      refine (Fintype.sum_equiv eAddr
        (fun j : Fin (2 ^ k) => ∑ o : Ω, p o * ((W (addrOf i) (addrOf j) : ℝ) *
          ((if σ o (uLeaf j, sMYp3) = true then (1 : ℝ) else 0) -
           (if σ o (uLeaf j, sMYn3) = true then (1 : ℝ) else 0))))
        (fun b : Addr k => (W a b : ℝ) * (pr (uLeaf (toFin b), sMYp3) - pr (uLeaf (toFin b), sMYn3)))
        (fun j => by
          rw [hai, hpr_eq, hpr_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
          have hjb : toFin (eAddr j) = j := eAddr.symm_apply_apply j
          have hej : eAddr j = addrOf j := rfl
          rw [hjb, hej]; refine Finset.sum_congr rfl fun o _ => by ring))
    shift_eq := fun j hj2 hjl => by
      rw [htoFin_addr, htoFin_addr]
      let i : ℕ := j - 1
      have hi1 : 1 ≤ i := by omega
      have hi2 : i ≤ 2 ^ k - 3 := by omega
      have hij : i + 1 = j := by omega
      have hdisj : pr (uLeaf ⟨i + 1, by omega⟩, sMX3) + pr (lLeaf ⟨i, by omega⟩, sLT) =
          pr (lLeaf ⟨i, by omega⟩, sLShiftLHS) :=
        hpr_disj _ _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.1 i hi1 hi2
      have heq : pr (lLeaf ⟨i, by omega⟩, sLShiftLHS) = pr (lLeaf ⟨i, by omega⟩, sLQ) := by
        have hcond : 1 ≤ i ∧ i ≤ 2 ^ k - 2 := ⟨hi1, by omega⟩
        simpa [walshHostedSys, walshEqn, lLeaf, pr, hcond] using hmeets.count (lLeaf ⟨i, by omega⟩, ⟨1, by decide⟩)
      have hfin : (⟨i + 1, by omega⟩ : Fin (2 ^ k)) = ⟨j, by omega⟩ := Fin.ext hij
      rw [hfin] at hdisj
      dsimp only [i] at hdisj heq ⊢
      linarith
    top_shift := fun _ => by
      rw [htoFin_addr]
      have hdisj : pr (uLeaf lastIdx, sUH0) + pr (lLeaf ⟨2 ^ k - 2, by omega⟩, sLT) =
          pr (lLeaf ⟨2 ^ k - 2, by omega⟩, sLShiftLHS) :=
        hpr_disj _ _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.1
      have heq : pr (lLeaf ⟨2 ^ k - 2, by omega⟩, sLShiftLHS) = pr (lLeaf ⟨2 ^ k - 2, by omega⟩, sLQ) := by
        have hcond : 1 ≤ 2 ^ k - 2 ∧ 2 ^ k - 2 ≤ 2 ^ k - 2 := ⟨by omega, le_rfl⟩
        simpa [walshHostedSys, walshEqn, lLeaf, pr, hcond] using hmeets.count (lLeaf ⟨2 ^ k - 2, by omega⟩, ⟨1, by decide⟩)
      linarith
    doub_eq := by
      -- Prove inductively `pr (.doub ⟨s, hs⟩, sDOut) = 2^(s+1) * pr (uLeaf lastIdx, sUH0)`!
      have hdstep : ∀ (s : ℕ) (hs : s < k),
          pr (.doub ⟨s, hs⟩, sDOut) = (2 : ℝ) ^ (s + 1) * pr (uLeaf lastIdx, sUH0) := by
        intro s; induction s with
        | zero =>
          intro hs
          have h0 : pr (.doub ⟨0, hs⟩, sDIn) = pr (uLeaf lastIdx, sUH0) :=
            hpr_copy _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.2.1
          have hcp : pr (.doub ⟨0, hs⟩, sDIn) = pr (.doub ⟨0, hs⟩, sDCopy) := by
            simpa [walshHostedSys, walshEqn, pr] using hmeets.count (.doub ⟨0, hs⟩, ⟨0, by decide⟩)
          have hdisj : pr (.doub ⟨0, hs⟩, sDIn) + pr (.doub ⟨0, hs⟩, sDCopy) = pr (.doub ⟨0, hs⟩, sDOut) :=
            hpr_disj _ _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.2.2.1 ⟨0, hs⟩
          simp only [zero_add, pow_one]; linarith
        | succ m ih =>
          intro hs
          have hlink : pr (.doub ⟨m + 1, hs⟩, sDIn) = pr (.doub ⟨m, by omega⟩, sDOut) :=
            hpr_copy _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.2.2.2.1 m hs
          have hcp : pr (.doub ⟨m + 1, hs⟩, sDIn) = pr (.doub ⟨m + 1, hs⟩, sDCopy) := by
            simpa [walshHostedSys, walshEqn, pr] using hmeets.count (.doub ⟨m + 1, hs⟩, ⟨0, by decide⟩)
          have hdisj : pr (.doub ⟨m + 1, hs⟩, sDIn) + pr (.doub ⟨m + 1, hs⟩, sDCopy) = pr (.doub ⟨m + 1, hs⟩, sDOut) :=
            hpr_disj _ _ _ fun o hpo => (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.2.2.1 ⟨m + 1, hs⟩
          rw [ih (by omega)] at hlink
          rw [pow_succ]; linarith
      have htop := hdstep (k - 1) (by omega)
      have hksub : k - 1 + 1 = k := by omega
      rwa [hksub] at htop
    pin_top := by
      rw [hpr_eq]
      have h1 : ∑ o : Ω, p o * (if σ o (.doub ⟨k - 1, by omega⟩, sDOut) = true then (1 : ℝ) else 0) = ∑ o : Ω, p o := by
        refine Finset.sum_congr rfl fun o _ => ?_
        by_cases hpo : p o = 0
        · simp [hpo]
        · have ht := (walshOk_decode k hk (hmeets.ok o hpo)).2.2.2.2.2.2.2.2
          simp [ht]
      rw [h1, hmeets.total]
  }
  have hsound := structuredWalsh_sound k hk S
  have hX1 : S.X (addrOf ⟨1, by omega⟩) =
      eventMass f.w {(lAnchor v₀, 0)} {(lRow (Sum.inl (v₀, sMX3)) false, 1)} := by
    dsimp [S]
    rw [htoFin_addr]
    exact hprob (v₀, sMX3)
  rw [← hX1]
  exact hsound

/-! ### Part 4: Scale-`r^(r-1)` integral completeness of `localGraph (walshHostedSys k hk)` -/

/-- Prefix-block unrolling helper: given nonneg integer weights `w : Fin M → ℕ` summing to `A ≤ s`,
there exists a map `blk : Fin s → Option (Fin M)` whose fibers have exact cardinalities `w m`
and whose `isSome` support is `{o : Fin s | o.val < A}`! -/
private lemma exists_block_unroll {M s : ℕ} (w : Fin M → ℕ) (hsum : ∑ m : Fin M, w m ≤ s) :
    ∃ blk : Fin s → Option (Fin M),
      (∀ o : Fin s, (blk o).isSome ↔ o.val < ∑ m : Fin M, w m) ∧
      (∀ m : Fin M, (Finset.univ.filter fun o : Fin s => blk o = some m).card = w m) := by
  let pref (i : ℕ) : ℕ := ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.val < i), w m
  have hpref0 : pref 0 = 0 := by simp [pref]
  have hprefM : pref M = ∑ m : Fin M, w m := by
    dsimp [pref]; congr 1; ext m; simp
  have hpref_step : ∀ m : Fin M, pref (m.val + 1) = pref m.val + w m := fun m => by
    dsimp [pref]
    have hsplit : (Finset.univ.filter fun x : Fin M => x.val < m.val + 1) =
        insert m (Finset.univ.filter fun x : Fin M => x.val < m.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hx; by_cases heq : x.val = m.val
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr (by omega)
      · rintro (rfl | hx) <;> omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hpref_mono : ∀ i j : ℕ, i ≤ j → pref i ≤ pref j := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.1 hm).2 hij⟩) (fun _ _ _ => Nat.zero_le _)
  have hex_blk : ∀ o : Fin s, o.val < pref M → ∃! m : Fin M, pref m.val ≤ o.val ∧ o.val < pref (m.val + 1) := by
    intro o ho
    have hne : (Finset.univ.filter fun m : Fin M => o.val < pref (m.val + 1)).Nonempty := by
      rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simp [pref] at ho
      · refine ⟨⟨M - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        simpa [show M - 1 + 1 = M by omega] using ho
    let S := Finset.univ.filter fun m : Fin M => o.val < pref (m.val + 1)
    let m0 := S.min' hne
    have hm0_lt : o.val < pref (m0.val + 1) := (Finset.mem_filter.1 (Finset.min'_mem S hne)).2
    have hm0_ge : pref m0.val ≤ o.val := by
      by_cases hz : m0.val = 0
      · rw [hz, hpref0]; exact Nat.zero_le _
      · let prev : Fin M := ⟨m0.val - 1, by omega⟩
        by_contra hlt; push Not at hlt
        have hmem : prev ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa [prev, show m0.val - 1 + 1 = m0.val by omega] using hlt⟩
        have hle := Finset.min'_le S prev hmem
        have : m0.val ≤ m0.val - 1 := hle
        omega
    refine ⟨m0, ⟨hm0_ge, hm0_lt⟩, fun m ⟨hge, hlt⟩ => ?_⟩
    by_contra hne_m
    rcases lt_or_gt_of_ne (fun h => hne_m (Fin.ext h)) with h1 | h2
    · have := hpref_mono (m.val + 1) m0.val (by omega); omega
    · have := hpref_mono (m0.val + 1) m.val (by omega); omega
  classical
  let blk : Fin s → Option (Fin M) := fun o =>
    if ho : o.val < pref M then some (Classical.choose (hex_blk o ho)) else none
  refine ⟨blk, fun o => ?_, fun m => ?_⟩
  · dsimp only [blk]; split_ifs with ho <;> simp [ho, ← hprefM]
  · have hfilt : (Finset.univ.filter fun o : Fin s => blk o = some m) =
        Finset.univ.filter fun o : Fin s => pref m.val ≤ o.val ∧ o.val < pref (m.val + 1) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blk]
      split_ifs with ho
      · simp only [Option.some.injEq]
        have hsp := Classical.choose_spec (hex_blk o ho)
        constructor
        · rintro rfl; exact hsp.1
        · intro hm; exact (hsp.2 m hm).symm
      · simp only [false_iff]
        intro ⟨_, hlt⟩
        have hle := hpref_mono (m.val + 1) M (by omega)
        exact ho (lt_of_lt_of_le hlt hle)
    rw [hfilt]
    have hle_s : pref (m.val + 1) ≤ s := (hpref_mono (m.val + 1) M (by omega)).trans (hprefM ▸ hsum)
    have hbij : (Finset.univ.filter fun o : Fin s => pref m.val ≤ o.val ∧ o.val < pref (m.val + 1)).card =
        (Finset.range (w m)).card := by
      refine Finset.card_bij (fun o _ => o.val - pref m.val) ?_ ?_ ?_
      · intro o ho
        have ⟨h1, h2⟩ := (Finset.mem_filter.1 ho).2
        rw [hpref_step] at h2
        exact Finset.mem_range.2 (by omega)
      · intro o1 ho1 o2 ho2 heq
        have h1 := (Finset.mem_filter.1 ho1).2.1
        have h2 := (Finset.mem_filter.1 ho2).2.1
        exact Fin.ext (by omega)
      · intro t ht
        have htl := Finset.mem_range.1 ht
        have hlt_step : pref m.val + t < pref (m.val + 1) := by rw [hpref_step]; omega
        refine ⟨⟨pref m.val + t, lt_of_lt_of_le hlt_step hle_s⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, hlt_step⟩, by dsimp; omega⟩
    rw [hbij, Finset.card_range]

set_option maxHeartbeats 6000000 in
/-- **Scale-`r^(r-1)` integral completeness of `localGraph (walshHostedSys k hk)`**:
for EVERY `k ≥ 2` (`r = 2 ^ k ≥ 4`), there exists `l : IntColoring (localGraph (walshHostedSys k hk)) 3 (r ^ (r - 1))`
whose event count on the intra-node veto pair `(a, b)` equals `1`! -/
theorem walshLocal_integral (k : ℕ) (hk : 2 ≤ k) :
    let r : ℕ := 2 ^ k
    let v₀ : WalshEmbNode k := .upper (Fin.last k) ⟨1, by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      change 1 < 2 ^ k; omega⟩
    ∃ l : IntColoring (localGraph (walshHostedSys k hk)) 3 (r ^ (r - 1)),
      intEvent l.w {(lAnchor v₀, 0)} {(lRow (Sum.inl (v₀, sMX3)) false, 1)} = 1 := by
  intro r v₀
  have hr4 : 4 ≤ r := by
    dsimp [r]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  set s : ℕ := r ^ (r - 1) with hs_def
  have hs_pos : 0 < s := pow_pos (by omega) _
  -- Extract the exact integer solution from `PlanarSuperexp.structuredWalsh_integral k hk`!
  obtain ⟨X, Yp, Yn, P, N, T, Q, h_r1, h_r, hX1, hhr_eq, hhr_mul, hbounds, hhr1_b,
    hleaf_eq, hPN_eq, hQT_eq, hshift_eq, htop_eq, hbudget⟩ := structuredWalsh_integral k hk
  -- Unroll the `3 * r` trial blocks `(tag, leaf)` into `blk : Fin s → Option (Fin (3 * r))`!
  let wNat : Fin (3 * r) → ℕ := fun m =>
    let j : Fin r := ⟨m.val % r, Nat.mod_lt _ (by omega)⟩
    if m.val / r = 0 then (X (addrOf j)).toNat
    else if m.val / r = 1 then (Yp (addrOf j)).toNat
    else (Yn (addrOf j)).toNat
  let eAddr : Fin r ≃ Addr k := Equiv.ofBijective (@addrOf k) (addrOf_bijective k)
  have hsum_X : ∑ j : Fin r, (X (addrOf j)).toNat = (∑ a : Addr k, X a).toNat := by
    have hnn : ∀ a : Addr k, 0 ≤ X a := fun a => (hbounds a).1
    have h1 : ((∑ j : Fin r, (X (addrOf j)).toNat : ℕ) : ℤ) = ∑ a : Addr k, X a := by
      push_cast
      have h2 : ∑ j : Fin r, ((X (addrOf j)).toNat : ℤ) = ∑ j : Fin r, X (addrOf j) :=
        Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hnn _)
      rw [h2]; exact Equiv.sum_comp eAddr X
    omega
  have hsum_Yp : ∑ j : Fin r, (Yp (addrOf j)).toNat = (∑ a : Addr k, Yp a).toNat := by
    have hnn : ∀ a : Addr k, 0 ≤ Yp a := fun a => (hbounds a).2.2.1
    have h1 : ((∑ j : Fin r, (Yp (addrOf j)).toNat : ℕ) : ℤ) = ∑ a : Addr k, Yp a := by
      push_cast
      have h2 : ∑ j : Fin r, ((Yp (addrOf j)).toNat : ℤ) = ∑ j : Fin r, Yp (addrOf j) :=
        Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hnn _)
      rw [h2]; exact Equiv.sum_comp eAddr Yp
    omega
  have hsum_Yn : ∑ j : Fin r, (Yn (addrOf j)).toNat = (∑ a : Addr k, Yn a).toNat := by
    have hnn : ∀ a : Addr k, 0 ≤ Yn a := fun a => (hbounds a).2.2.2.2.1
    have h1 : ((∑ j : Fin r, (Yn (addrOf j)).toNat : ℕ) : ℤ) = ∑ a : Addr k, Yn a := by
      push_cast
      have h2 : ∑ j : Fin r, ((Yn (addrOf j)).toNat : ℤ) = ∑ j : Fin r, Yn (addrOf j) :=
        Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (hnn _)
      rw [h2]; exact Equiv.sum_comp eAddr Yn
    omega
  have hsum_w : ∑ m : Fin (3 * r), wNat m =
      (∑ j : Fin r, (X (addrOf j)).toNat) + (∑ j : Fin r, (Yp (addrOf j)).toNat) + (∑ j : Fin r, (Yn (addrOf j)).toNat) := by
    let e3 : Fin 3 × Fin r ≃ Fin (3 * r) :=
      { toFun := fun ⟨t, j⟩ => ⟨t.val * r + j.val, by have := t.isLt; have := j.isLt; nlinarith⟩
        invFun := fun m => (⟨m.val / r, by have := m.isLt; exact Nat.div_lt_of_lt_mul (by linarith)⟩,
                            ⟨m.val % r, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨t, j⟩ => by
          ext <;> dsimp
          · rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
          · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        right_inv := fun m => by ext; dsimp; exact Nat.div_add_mod' m.val r }
    rw [← Equiv.sum_comp e3 wNat, Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : ∀ j : Fin r, wNat (e3 (0, j)) = (X (addrOf j)).toNat := fun j => by
      have hd : (0 * r + j.val) / r = 0 := by rw [Nat.zero_mul, zero_add, Nat.div_eq_of_lt j.isLt]
      have hm : (0 * r + j.val) % r = j.val := by rw [Nat.zero_mul, zero_add, Nat.mod_eq_of_lt j.isLt]
      have hf : (⟨(0 * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext hm
      change (if (0 * r + j.val) / r = 0 then (X (addrOf ⟨(0 * r + j.val) % r, _⟩)).toNat else _) = _
      rw [hd, ite_eq_left rfl, hf]
    have h1 : ∀ j : Fin r, wNat (e3 (1, j)) = (Yp (addrOf j)).toNat := fun j => by
      have hd : (1 * r + j.val) / r = 1 := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
      have hm : (1 * r + j.val) % r = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hf : (⟨(1 * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext hm
      change (if (1 * r + j.val) / r = 0 then _ else if (1 * r + j.val) / r = 1 then (Yp (addrOf ⟨(1 * r + j.val) % r, _⟩)).toNat else _) = _
      rw [hd, ite_eq_right (by decide), ite_eq_left rfl, hf]
    have h2 : ∀ j : Fin r, wNat (e3 (2, j)) = (Yn (addrOf j)).toNat := fun j => by
      have hd : (2 * r + j.val) / r = 2 := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
      have hm : (2 * r + j.val) % r = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hf : (⟨(2 * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext hm
      change (if (2 * r + j.val) / r = 0 then _ else if (2 * r + j.val) / r = 1 then _ else (Yn (addrOf ⟨(2 * r + j.val) % r, _⟩)).toNat) = _
      rw [hd, ite_eq_right (by decide), ite_eq_right (by decide), hf]
    simp_rw [h0, h1, h2]
  set a0 : ℕ := ∑ m : Fin (3 * r), wNat m with ha0_def
  have ha0_add_h : a0 + r ^ (r - 2) < s := by
    have hhr1_val : h_r1 = (r : ℤ) ^ (r - 2) := by
      have hs_step : (r : ℤ) ^ (r - 1) = (r : ℤ) * (r : ℤ) ^ (r - 2) := by
        have : r - 1 = (r - 2) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      have hne : (r : ℤ) ≠ 0 := by omega
      have : (r : ℤ) * h_r1 = (r : ℤ) * (r : ℤ) ^ (r - 2) := by rw [← hhr_mul, hhr_eq, hs_step]
      exact mul_left_cancel₀ hne this
    have hsumZ : (a0 : ℤ) = (∑ i : Addr k, X i) + (∑ i : Addr k, (Yp i + Yn i)) := by
      rw [hsum_w, Nat.cast_add, Nat.cast_add, hsum_X, hsum_Yp, hsum_Yn, Finset.sum_add_distrib]
      have hx : 0 ≤ ∑ i : Addr k, X i := Finset.sum_nonneg fun i _ => (hbounds i).1
      have hyp : 0 ≤ ∑ i : Addr k, Yp i := Finset.sum_nonneg fun i _ => (hbounds i).2.2.1
      have hyn : 0 ≤ ∑ i : Addr k, Yn i := Finset.sum_nonneg fun i _ => (hbounds i).2.2.2.2.1
      omega
    have hltZ : (a0 : ℤ) + (r : ℤ) ^ (r - 2) < (r : ℤ) ^ (r - 1) := by linarith [hbudget]
    exact_mod_cast hltZ
  obtain ⟨blk, hblk_some, hblk_card⟩ := exists_block_unroll wNat (by omega : a0 ≤ s)
  -- Helper predicates on trial `o : Fin s`!
  let rot (o : Fin s) : ℕ := (o.val + s - a0) % s
  have hrot_bij : Function.Bijective (fun o : Fin s => (⟨rot o, Nat.mod_lt _ hs_pos⟩ : Fin s)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun o1 o2 heq => ?_, rfl⟩
    have hval : (o1.val + s - a0) % s = (o2.val + s - a0) % s := congrArg Fin.val heq
    apply Fin.ext
    by_cases h1 : o1.val < a0 <;> by_cases h2 : o2.val < a0
    · have m1 : (o1.val + s - a0) % s = o1.val + s - a0 := Nat.mod_eq_of_lt (by omega)
      have m2 : (o2.val + s - a0) % s = o2.val + s - a0 := Nat.mod_eq_of_lt (by omega)
      omega
    · have m1 : (o1.val + s - a0) % s = o1.val + s - a0 := Nat.mod_eq_of_lt (by omega)
      have m2 : (o2.val + s - a0) % s = o2.val - a0 := by
        rw [show o2.val + s - a0 = (o2.val - a0) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have m1 : (o1.val + s - a0) % s = o1.val - a0 := by
        rw [show o1.val + s - a0 = (o1.val - a0) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have m2 : (o2.val + s - a0) % s = o2.val + s - a0 := Nat.mod_eq_of_lt (by omega)
      omega
    · have m1 : (o1.val + s - a0) % s = o1.val - a0 := by
        rw [show o1.val + s - a0 = (o1.val - a0) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have m2 : (o2.val + s - a0) % s = o2.val - a0 := by
        rw [show o2.val + s - a0 = (o2.val - a0) + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  -- Read `(tag, leaf)` from `blk o`:
  let isX (o : Fin s) : Bool := match blk o with | some m => decide (m.val / r = 0) | none => false
  let isYp (o : Fin s) : Bool := match blk o with | some m => decide (m.val / r = 1) | none => false
  let isYn (o : Fin s) : Bool := match blk o with | some m => decide (m.val / r = 2) | none => false
  let isAct (o : Fin s) : Bool := (blk o).isSome
  let leafOf (o : Fin s) : Fin r := match blk o with | some m => ⟨m.val % r, Nat.mod_lt _ (by omega)⟩ | none => ⟨0, by omega⟩
  -- For `o : Fin s`, `uInd (d, a)` is true iff `isAct o` and `a.val = (leafOf o).val / 2^(k - d)`!
  let indB (o : Fin s) (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) : Bool :=
    isAct o && decide (a.val = (leafOf o).val / 2 ^ (k - d.val))
  let bitB (o : Fin s) (d : Fin k) : Bool :=
    isAct o && decide ((revAddrOf (leafOf o) d).val = 1)
  let rsumB (o : Fin s) (d : Fin k) (a : Fin (2 ^ d.val)) : Bool :=
    bitB o d && decide (a.val ≤ (leafOf o).val / 2 ^ (k - d.val))
  let parB (o : Fin s) (d : Fin (k + 1)) (a : Fin (2 ^ d.val)) : Bool :=
    decide ((∑ t : Fin d.val,
      (((a.val / 2 ^ (d.val - 1 - t.val)) % 2) *
       (if bitB o ⟨t.val, by have := d.isLt; omega⟩ then 1 else 0))) % 2 = 1)
  let doubL (t : ℕ) : ℕ := 2 ^ t * r ^ (r - 2)
  let h0B (o : Fin s) : Bool := decide (rot o < doubL 0)
  -- Explicit trial assignment `σ : Fin s → WW k → Bool`!
  let σ : Fin s → WW k → Bool := fun o w =>
    match w with
    | (.upper d a, slot) =>
      if hdk : d.val < k then
        match slot.val with
        | 0 => false
        | 1 => indB o d a
        | 2 => isX o
        | 3 => isYp o
        | 4 => isYn o
        | 5 => indB o ⟨d.val + 1, by omega⟩ ⟨2 * a.val, by have := a.isLt; rw [pow_succ]; omega⟩
        | 6 => indB o ⟨d.val + 1, by omega⟩ ⟨2 * a.val + 1, by have := a.isLt; rw [pow_succ]; omega⟩
        | 7 => rsumB o ⟨d.val, hdk⟩ a
        | 8 => if ha : a.val + 1 < 2 ^ d.val then rsumB o ⟨d.val, hdk⟩ ⟨a.val + 1, ha⟩ else false
        | 9 => isYp o || isYn o
        | _ => false
      else
        let ind := indB o d a
        match slot.val with
        | 0 => false
        | 1 => ind
        | 2 => isX o
        | 3 => isYp o
        | 4 => isYn o
        | 9 => isYp o || isYn o
        | 10 => !ind && !isX o
        | 11 => ind && !isX o
        | 12 => !ind && isX o
        | 13 => ind && isX o
        | 14 => !ind && !isYp o
        | 15 => ind && !isYp o
        | 16 => !ind && isYp o
        | 17 => ind && isYp o
        | 18 => !ind && !isYn o
        | 19 => ind && !isYn o
        | 20 => !ind && isYn o
        | 21 => ind && isYn o
        | 22 => h0B o
        | 23 => h0B o || (isYp o || isYn o)
        | _ => false
    | (.archUp d, slot) => if slot.val = 1 then bitB o d else false
    | (.archLow d, slot) => if slot.val = 1 then bitB o d else false
    | (.lower d a, slot) =>
      if hdk : d.val < k then
        let pv := parB o d a
        let bv := bitB o ⟨d.val, hdk⟩
        match slot.val with
        | 0 => false
        | 1 => pv
        | 2 => bv
        | 3 => xor pv bv
        | 4 => !pv && !bv
        | 5 => pv && !bv
        | 6 => !pv && bv
        | 7 => pv && bv
        | _ => false
      else
        have hdeq : d.val = k := by have := d.isLt; omega
        let iFin : Fin r := ⟨a.val, by simpa [r, hdeq] using a.isLt⟩
        let ind := indB o (Fin.last k) iFin
        let pv := parB o d a
        let qv := (isYp o && !pv) || (isYn o && pv)
        let tv := (isYp o && pv) || (isYn o && !pv)
        let nextX :=
          if h1 : 1 ≤ a.val ∧ a.val + 2 ≤ 2 ^ k - 1 then
            indB o (Fin.last k) ⟨a.val + 1, by dsimp [r]; omega⟩ && isX o
          else if a.val = 2 ^ k - 2 then h0B o
          else false
        match slot.val with
        | 0 => false
        | 1 => pv
        | 2 => isX o
        | 3 => isYp o
        | 4 => isYn o
        | 5 => ind && isX o
        | 6 => ind && isYp o
        | 7 => ind && isYn o
        | 8 => h0B o
        | 9 => !isX o && !pv
        | 10 => isX o && !pv
        | 11 => !isX o && pv
        | 12 => isX o && pv
        | 13 => !isYp o && !pv
        | 14 => isYp o && !pv
        | 15 => !isYp o && pv
        | 16 => isYp o && pv
        | 17 => !isYn o && !pv
        | 18 => isYn o && !pv
        | 19 => !isYn o && pv
        | 20 => isYn o && pv
        | 21 => qv
        | 22 => tv
        | 23 => (ind && isYp o) || (isX o && pv)
        | 24 => (ind && isYn o) || (isX o && !pv)
        | 25 => nextX
        | 26 => nextX || tv
        | _ => false
    | (.doub t, slot) =>
      match slot.val with
      | 0 => false
      | 1 => decide (rot o < doubL t.val)
      | 2 => decide (doubL t.val ≤ rot o ∧ rot o < 2 * doubL t.val)
      | 3 => decide (rot o < 2 * doubL t.val)
      | _ => false
  -- Verify `h0B o` is disjoint from `isAct o` (hence from `isYp o || isYn o`)!
  have hh0_disj_act : ∀ o : Fin s, ¬ (h0B o = true ∧ isAct o = true) := by
    intro o ⟨hh, ha⟩
    have ho_lt : o.val < a0 := (hblk_some o).1 ha
    have hrot_eq : rot o = o.val + s - a0 := Nat.mod_eq_of_lt (by omega)
    have hlt : rot o < r ^ (r - 2) := by simpa [h0B, doubL] using hh
    omega
  -- Verify tags `isX, isYp, isYn` are pairwise disjoint and `isAct o = (isX o || (isYp o || isYn o))`!
  have htags : ∀ o : Fin s,
      ¬ (isYp o = true ∧ isYn o = true) ∧
      ¬ (isX o = true ∧ (isYp o || isYn o) = true) ∧
      isAct o = (isX o || (isYp o || isYn o)) := by
    intro o; dsimp [isX, isYp, isYn, isAct]
    cases hm : blk o with
    | none => simp
    | some m =>
      have hdiv : m.val / r < 3 := Nat.div_lt_of_lt_mul (show m.val < r * 3 by have := m.isLt; linarith)
      have hcases : m.val / r = 0 ∨ m.val / r = 1 ∨ m.val / r = 2 := by
        generalize m.val / r = q at hdiv ⊢; omega
      rcases hcases with h | h | h <;> simp [h]
  -- Helper: `σ o (u, sCF) = false` for all `u`!
  have hσ_cf : ∀ o u, σ o (u, sCF) = false := fun o u => by
    cases u with
    | upper d a => dsimp [σ, sCF]; split_ifs <;> rfl
    | lower d a => dsimp [σ, sCF]; split_ifs <;> rfl
    | archUp d => rfl
    | archLow d => rfl
    | doub t => rfl
  -- Step 1: Verify `∀ o, (walshHostedSys k hk).sys.Ok (σ o)`!
  have hok : ∀ o : Fin s, (walshHostedSys k hk).sys.Ok (σ o) := by
    intro o ⟨u, ⟨idx, hidx⟩⟩
    cases u with
    | upper d a =>
      by_cases hdk : d.val < k
      · interval_cases idx <;> (dsimp [walshHostedSys, walshLit, NC]; simp only [hdk, ↓reduceDIte])
        · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with hd0
          · apply holds_disj
            · simpa [σ, hdk] using (htags o).1
            · simp [σ, hdk]
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with hd0
          · apply holds_disj
            · simpa [σ, hdk] using (htags o).2.1
            · dsimp only [σ, indB]
              simp only [hdk, ↓reduceDIte]
              simp only [hd0, Nat.sub_zero]
              have ha0 : a.val = 0 := by
                have ha := Nat.lt_of_lt_of_eq a.isLt (by rw [hd0, pow_zero])
                omega
              have hdiv0 : (leafOf o).val / 2 ^ k = 0 := Nat.div_eq_of_lt (leafOf o).isLt
              simp only [ha0, hdiv0, decide_true, Bool.and_true]
              exact (htags o).2.2
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with hd0
          · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, show d.val - 1 < k by omega]
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with hd0
          · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, show d.val - 1 < k by omega]
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with hd0
          · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, show d.val - 1 < k by omega]
          · exact holds_constF (hσ_cf o (.upper d a))
        · apply holds_copy (hσ_cf o _)
          dsimp [σ, upperChild]; split_ifs <;> simp
        · apply holds_copy (hσ_cf o _)
          dsimp [σ, upperChild]; split_ifs <;> simp
        · apply holds_disj
          · simp only [σ, hdk, ↓reduceDIte, indB, Bool.and_eq_true, decide_eq_true_eq]
            rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
          · simp only [σ, hdk, ↓reduceDIte, indB]
            have hdiv : (leafOf o).val / 2 ^ (k - d.val) = ((leafOf o).val / 2 ^ (k - (d.val + 1))) / 2 := by
              have : 2 ^ (k - d.val) = 2 ^ (k - (d.val + 1)) * 2 := by rw [← pow_succ]; congr 1; omega
              rw [this, ← Nat.div_div_eq_div_mul]
            cases isAct o
            · simp
            · simp only [Bool.true_and, hdiv]
              by_cases h1 : a.val = (leafOf o).val / 2 ^ (k - (d.val + 1)) / 2
              · have hmod := Nat.div_add_mod ((leafOf o).val / 2 ^ (k - (d.val + 1))) 2
                have hm2 : (leafOf o).val / 2 ^ (k - (d.val + 1)) % 2 = 0 ∨
                    (leafOf o).val / 2 ^ (k - (d.val + 1)) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
                rcases hm2 with hm | hm
                · have he0 : 2 * a.val = (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                  have he1 : 2 * a.val + 1 ≠ (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                  rw [decide_eq_true h1, decide_eq_true he0, decide_eq_false he1]; rfl
                · have he0 : 2 * a.val ≠ (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                  have he1 : 2 * a.val + 1 = (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                  rw [decide_eq_true h1, decide_eq_false he0, decide_eq_true he1]; rfl
              · have hne0 : 2 * a.val ≠ (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                have hne1 : 2 * a.val + 1 ≠ (leafOf o).val / 2 ^ (k - (d.val + 1)) := by omega
                simp [h1, hne0, hne1]
        · split_ifs with ha
          · apply holds_copy (hσ_cf o _); simp [σ, hdk, ha]
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs with ha
          · have hdiv : (leafOf o).val / 2 ^ (k - (d.val + 1)) =
                2 * ((leafOf o).val / 2 ^ (k - d.val)) + (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val := by
              rw [revAddrOf_bit]
              have hp : 2 ^ (k - d.val) = 2 ^ (k - 1 - d.val) * 2 := by rw [← pow_succ]; congr 1; omega
              have hsub : k - (d.val + 1) = k - 1 - d.val := by omega
              rw [hsub, hp, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
            have hblt : (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val < 2 := (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val_lt
            apply holds_disj
            · simp only [σ, hdk, ha, ↓reduceDIte, indB, rsumB, bitB, Bool.and_eq_true, decide_eq_true_eq]
              rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
            · simp only [σ, hdk, ha, ↓reduceDIte, indB, rsumB, bitB]
              cases isAct o
              · simp
              · simp only [Bool.true_and]
                by_cases hbit : (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val = 1
                · simp only [hbit, decide_true, Bool.true_and]
                  by_cases hle : a.val ≤ (leafOf o).val / 2 ^ (k - d.val)
                  · by_cases heq : a.val = (leafOf o).val / 2 ^ (k - d.val)
                    · simp [hle, show 2 * a.val + 1 = (leafOf o).val / 2 ^ (k - (d.val + 1)) by omega]
                    · simp [hle, show a.val + 1 ≤ (leafOf o).val / 2 ^ (k - d.val) by omega]
                  · simp [hle, show ¬ (2 * a.val + 1 = (leafOf o).val / 2 ^ (k - (d.val + 1))) by omega,
                          show ¬ (a.val + 1 ≤ (leafOf o).val / 2 ^ (k - d.val)) by omega]
                · simp only [hbit, decide_false, Bool.false_and, Bool.or_false]
                  simp [show ¬ (2 * a.val + 1 = (leafOf o).val / 2 ^ (k - (d.val + 1))) by omega]
          · apply holds_copy (hσ_cf o _)
            have hdiv : (leafOf o).val / 2 ^ (k - (d.val + 1)) =
                2 * ((leafOf o).val / 2 ^ (k - d.val)) + (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val := by
              rw [revAddrOf_bit]
              have hp : 2 ^ (k - d.val) = 2 ^ (k - 1 - d.val) * 2 := by rw [← pow_succ]; congr 1; omega
              have hsub : k - (d.val + 1) = k - 1 - d.val := by omega
              rw [hsub, hp, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
            have hblt : (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val < 2 := (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val_lt
            have hmax : (leafOf o).val / 2 ^ (k - d.val) ≤ a.val := by
              have hp : 2 ^ k = 2 ^ d.val * 2 ^ (k - d.val) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdk)]
              have hj' : (leafOf o).val < 2 ^ d.val * 2 ^ (k - d.val) := Nat.lt_of_lt_of_eq (leafOf o).isLt hp
              have : (leafOf o).val / 2 ^ (k - d.val) < 2 ^ d.val := Nat.div_lt_of_lt_mul (by linarith)
              omega
            simp only [σ, hdk, ↓reduceDIte, rsumB, bitB, indB]
            cases isAct o
            · simp
            · simp only [Bool.true_and]
              by_cases hbit : (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val = 1 <;>
              by_cases heq : a.val ≤ (leafOf o).val / 2 ^ (k - d.val) <;>
                simp [hbit, heq, show 2 * a.val + 1 = (leafOf o).val / 2 ^ (k - (d.val + 1)) ↔
                  (revAddrOf (leafOf o) ⟨d.val, hdk⟩).val = 1 ∧ a.val ≤ (leafOf o).val / 2 ^ (k - d.val) by omega]
        all_goals exact holds_constF (hσ_cf o (.upper d a))
      · have hdeq : d.val = k := by have := d.isLt; omega
        have hp_lt : d.val - 1 < k := by omega
        interval_cases idx <;> (dsimp [walshHostedSys, walshLit, NC]; simp only [hdk, ↓reduceDIte])
        · exact holds_constF (hσ_cf o (.upper d a))
        · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, hp_lt]
        · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, hp_lt]
        · apply holds_copy (hσ_cf o _); simp [σ, hdk, upperParent, hp_lt]
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 0
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 1
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 2
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 3
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 0
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 1
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 2
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 3
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 0
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 1
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 2
        · exact holds_minterm (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) (by simp [σ, hdk]) 3
        · split_ifs
          · apply holds_disj; simpa [σ, hdk] using (htags o).1; simp [σ, hdk]
          · exact holds_constF (hσ_cf o (.upper d a))
        · split_ifs
          · apply holds_disj
            · simp only [σ, hdk, ↓reduceDIte]
              rintro ⟨hh, hty⟩; exact hh0_disj_act o ⟨hh, by rw [(htags o).2.2, hty, Bool.or_true]⟩
            · simp [σ, hdk]
          · exact holds_constF (hσ_cf o (.upper d a))
        all_goals exact holds_constF (hσ_cf o (.upper d a))
    | archUp d =>
      interval_cases idx <;> dsimp [walshHostedSys, walshLit, NC]
      · exact holds_constF (hσ_cf o (.archUp d))
      · apply holds_copy (hσ_cf o _)
        simp [σ, d.isLt, rsumB]
      all_goals exact holds_constF (hσ_cf o (.archUp d))
    | archLow d =>
      interval_cases idx <;> dsimp [walshHostedSys, walshLit, NC]
      · exact holds_constF (hσ_cf o (.archLow d))
      · apply holds_copy (hσ_cf o _); simp [σ]
      all_goals exact holds_constF (hσ_cf o (.archLow d))
    | lower d a =>
      -- Helper for `parB` step from `lowerParent`!
      have hpar_step : ∀ (hd0 : 0 < d.val),
          parB o d a =
            if a.val % 2 = 0 then parB o ⟨d.val - 1, by omega⟩ ⟨a.val / 2, by
              have ha := a.isLt
              have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
                conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]; rw [pow_succ, mul_comm]
              change a.val / 2 < 2 ^ (d.val - 1); omega⟩
            else xor (parB o ⟨d.val - 1, by omega⟩ ⟨a.val / 2, by
              have ha := a.isLt
              have hp : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
                conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]; rw [pow_succ, mul_comm]
              change a.val / 2 < 2 ^ (d.val - 1); omega⟩) (bitB o ⟨d.val - 1, by have := d.isLt; omega⟩) := by
        intro hd0
        set m := d.val - 1 with hm_def
        have hdm : d.val = m + 1 := by omega
        have hmk : m < k := by have := d.isLt; omega
        dsimp [parB]
        have hsum_split : ∑ t : Fin d.val,
            ((a.val / 2 ^ (d.val - 1 - t.val) % 2) * (if bitB o ⟨t.val, by have := d.isLt; omega⟩ then 1 else 0)) =
            (∑ t : Fin m, (((a.val / 2) / 2 ^ (m - 1 - t.val) % 2) * (if bitB o ⟨t.val, by omega⟩ then 1 else 0))) +
            ((a.val % 2) * (if bitB o ⟨m, hmk⟩ then 1 else 0)) := by
          have heq : ∑ t : Fin d.val, ((a.val / 2 ^ (d.val - 1 - t.val) % 2) * (if bitB o ⟨t.val, by have := d.isLt; omega⟩ then 1 else 0)) =
              ∑ t : Fin (m + 1), ((a.val / 2 ^ (m - t.val) % 2) * (if bitB o ⟨t.val, by omega⟩ then 1 else 0)) := by
            refine Finset.sum_bij (fun t _ => ⟨t.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
              (fun t1 _ t2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun t _ => ⟨⟨t.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun t _ => by simp [hm_def])
          rw [heq, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            congr 2
            simp only [Fin.val_castSucc]
            have hsub : m - t.val = (m - 1 - t.val) + 1 := by omega
            rw [hsub, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
          · simp
        rw [hsum_split]
        set S := ∑ t : Fin m, (((a.val / 2) / 2 ^ (m - 1 - t.val) % 2) * (if bitB o ⟨t.val, by omega⟩ then 1 else 0))
        have hS2 : S % 2 = 0 ∨ S % 2 = 1 := Nat.mod_two_eq_zero_or_one S
        have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := Nat.mod_two_eq_zero_or_one a.val
        rcases ha2 with ha | ha <;> rcases hS2 with hS | hS <;> cases hb : bitB o ⟨m, hmk⟩ <;>
          simp [ha, hS] <;> omega
      by_cases hdk : d.val < k
      · interval_cases idx <;> (dsimp [walshHostedSys, walshLit, NC]; simp only [hdk, ↓reduceDIte])
        · exact holds_constF (hσ_cf o (.lower d a))
        · split_ifs with hd0 ha2
          · apply holds_copy (hσ_cf o _)
            have hp := hpar_step hd0; simp only [ha2, ↓reduceIte] at hp
            dsimp only [σ, lowerParent]; simp only [hdk, show d.val - 1 < k by omega, ↓reduceDIte]; exact hp
          · apply holds_copy (hσ_cf o _)
            have hp := hpar_step hd0; simp only [ha2, ↓reduceIte] at hp
            dsimp only [σ, lowerParent]; simp only [hdk, show d.val - 1 < k by omega, ↓reduceDIte]; exact hp
          · apply holds_copy (hσ_cf o _)
            have hdzero : d.val = 0 := by omega
            have hp0 : parB o d a = false := by
              dsimp only [parB]
              rw [Finset.sum_eq_zero (fun t _ => absurd (by have := t.isLt; omega : t.val < 0) (Nat.not_lt_zero _))]
              rfl
            dsimp only [σ]; simp only [hdk, ↓reduceDIte]; exact hp0
        · split_ifs with ha0
          · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, ↓reduceDIte]
          · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, ↓reduceDIte]; simp
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 0
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 1
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 2
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 3
        · apply holds_disj
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]; cases parB o d a <;> cases bitB o ⟨d.val, hdk⟩ <;> decide
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]; cases parB o d a <;> cases bitB o ⟨d.val, hdk⟩ <;> decide
        all_goals exact holds_constF (hσ_cf o (.lower d a))
      · have hdeq : d.val = k := by have := d.isLt; omega
        have hd0 : 0 < d.val := by omega
        have hp_lt : d.val - 1 < k := by omega
        have hnot_last : ¬ ((Fin.last k).val < k) := by simp
        interval_cases idx <;> (dsimp [walshHostedSys, walshLit, NC]; simp only [hdk, ↓reduceDIte])
        · exact holds_constF (hσ_cf o (.lower d a))
        · split_ifs with ha2
          · apply holds_copy (hσ_cf o _)
            have hp := hpar_step hd0; simp only [ha2, ↓reduceIte] at hp
            dsimp only [σ, lowerParent]; simp only [hdk, hp_lt, ↓reduceDIte]; exact hp
          · apply holds_copy (hσ_cf o _)
            have hp := hpar_step hd0; simp only [ha2, ↓reduceIte] at hp
            dsimp only [σ, lowerParent]; simp only [hdk, hp_lt, ↓reduceDIte]; exact hp
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
        · split_ifs
          · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, hnot_last, ↓reduceDIte]
          · exact holds_constF (hσ_cf o (.lower d a))
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 0
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 1
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 2
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 3
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 0
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 1
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 2
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 3
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 0
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 1
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 2
        · exact holds_minterm (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) (by dsimp only [σ]; simp only [hdk, ↓reduceDIte]; rfl) 3
        · apply holds_disj
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte, Bool.and_eq_true]
            rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact (htags o).1 ⟨h1, h2⟩
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
        · apply holds_disj
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte, Bool.and_eq_true]
            rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact (htags o).1 ⟨h1, h2⟩
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
        · apply holds_disj
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte, Bool.and_eq_true]
            rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; exact (htags o).2.1 ⟨h2, by simp [h1]⟩
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
        · apply holds_disj
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte, Bool.and_eq_true]
            rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; exact (htags o).2.1 ⟨h2, by simp [h1]⟩
          · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
        · split_ifs with h1 h2
          · apply holds_copy (hσ_cf o _); dsimp only [σ]; simp only [hdk, h1, and_self, ↓reduceDIte]
          · apply holds_copy (hσ_cf o _)
            have hnot1 : ¬ (1 ≤ 2 ^ k - 2 ∧ 2 ^ k - 2 + 2 ≤ 2 ^ k - 1) := by omega
            dsimp only [σ]; simp only [hdk, h2, hnot1, ↓reduceDIte, ↓reduceIte]
          · exact holds_constF (hσ_cf o (.lower d a))
        · split_ifs with h1
          · apply holds_disj
            · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
              split_ifs with h1' h2'
              · rintro ⟨hx, ht⟩
                have hX : isX o = true := (Bool.and_eq_true_iff.1 hx).2
                have hY : (isYp o || isYn o) = true := by
                  cases hyp : isYp o <;> cases hyn : isYn o <;> simp_all
                exact (htags o).2.1 ⟨hX, hY⟩
              · rintro ⟨hh, ht⟩
                have hY : (isYp o || isYn o) = true := by
                  cases hyp : isYp o <;> cases hyn : isYn o <;> simp_all
                exact hh0_disj_act o ⟨hh, by rw [(htags o).2.2, hY, Bool.or_true]⟩
              · rintro ⟨hf, _⟩; cases hf
            · dsimp only [σ]; simp only [hdk, ↓reduceDIte]
          · exact holds_constF (hσ_cf o (.lower d a))
    | doub t =>
      interval_cases idx <;> simp only [walshHostedSys, walshLit]
      · exact holds_constF (hσ_cf o (.doub t))
      · split_ifs with ht0
        · apply holds_copy (hσ_cf o _)
          have hnot_last : ¬ ((Fin.last k).val < k) := by simp
          simp [σ, ht0, h0B]
        · apply holds_copy (hσ_cf o _)
          have h2 : doubL t.val = 2 * doubL (t.val - 1) := by
            dsimp [doubL]; conv_lhs => rw [show t.val = (t.val - 1) + 1 by omega, pow_succ]
            ring
          simp [σ, h2]
      · apply holds_disj
        · simp only [σ, decide_eq_true_eq]; omega
        · simp only [σ]; by_cases h1 : rot o < doubL t.val <;> by_cases h2 : rot o < 2 * doubL t.val <;> simp [h1, h2] <;> omega
      · split_ifs with htop
        · apply holds_constT
          simp only [σ, decide_eq_true_eq]
          have heq : 2 * doubL t.val = s := by
            dsimp [doubL]; rw [hs_def, htop]
            have hpow : 2 * 2 ^ (k - 1) = r := by
              dsimp [r]; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
            have hstep : r ^ (r - 1) = r * r ^ (r - 2) := by
              conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
            rw [← mul_assoc, hpow, hstep]
          rw [heq]; exact Nat.mod_lt _ hs_pos
        · exact holds_constF (hσ_cf o (.doub t))
      all_goals exact holds_constF (hσ_cf o (.doub t))
  -- Step 2: Compute exact trial counts of `X, Yp, Yn, P, N, Q, T, h0, dIn, dCopy`!
  have hcnt_X : ∀ j : Fin r, (Finset.univ.filter fun o : Fin s =>
      indB o (Fin.last k) j = true ∧ isX o = true).card = (X (addrOf j)).toNat := by
    intro j
    let m : Fin (3 * r) := ⟨j.val, by have := j.isLt; omega⟩
    have hfilt : (Finset.univ.filter fun o : Fin s => indB o (Fin.last k) j = true ∧ isX o = true) =
        (Finset.univ.filter fun o : Fin s => blk o = some m) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indB, isAct, isX, leafOf,
        Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one, Bool.and_eq_true, decide_eq_true_eq]
      cases hm : blk o with
      | none => simp
      | some m' =>
        simp only [Option.isSome_some, true_and, Option.some.injEq]
        constructor
        · rintro ⟨hmod, hdiv⟩
          apply Fin.ext; dsimp [m]
          have hdiv' : m'.val / r = 0 := of_decide_eq_true hdiv
          have hdm := Nat.div_add_mod m'.val r
          rw [hdiv', ← hmod] at hdm; linarith
        · rintro rfl; dsimp [m]
          exact ⟨(Nat.mod_eq_of_lt j.isLt).symm, decide_eq_true (Nat.div_eq_of_lt j.isLt)⟩
    rw [hfilt, hblk_card m]
    dsimp [wNat, m]
    have hf : (⟨j.val % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simp [Nat.div_eq_of_lt j.isLt, hf]
  have hcnt_Yp : ∀ j : Fin r, (Finset.univ.filter fun o : Fin s =>
      indB o (Fin.last k) j = true ∧ isYp o = true).card = (Yp (addrOf j)).toNat := by
    intro j
    let m : Fin (3 * r) := ⟨r + j.val, by have := j.isLt; omega⟩
    have hfilt : (Finset.univ.filter fun o : Fin s => indB o (Fin.last k) j = true ∧ isYp o = true) =
        (Finset.univ.filter fun o : Fin s => blk o = some m) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indB, isAct, isYp, leafOf,
        Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one, Bool.and_eq_true, decide_eq_true_eq]
      cases hm : blk o with
      | none => simp
      | some m' =>
        simp only [Option.isSome_some, true_and, Option.some.injEq]
        constructor
        · rintro ⟨hmod, hdiv⟩
          apply Fin.ext; dsimp [m]
          have hdiv' : m'.val / r = 1 := of_decide_eq_true hdiv
          have hdm := Nat.div_add_mod m'.val r
          rw [hdiv', ← hmod] at hdm; linarith
        · rintro rfl; dsimp [m]
          have h1 : (r + j.val) % r = j.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
          have h2 : (r + j.val) / r = 1 := by
            rw [show r + j.val = r * 1 + j.val by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
          exact ⟨h1.symm, decide_eq_true h2⟩
    rw [hfilt, hblk_card m]
    dsimp [wNat, m]
    have h1 : (r + j.val) % r = j.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
    have h2 : (r + j.val) / r = 1 := by
      rw [show r + j.val = r * 1 + j.val by ring, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    have hf : (⟨(r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext h1
    rw [h2, ite_eq_right (by decide), ite_eq_left rfl, hf]
  have hcnt_Yn : ∀ j : Fin r, (Finset.univ.filter fun o : Fin s =>
      indB o (Fin.last k) j = true ∧ isYn o = true).card = (Yn (addrOf j)).toNat := by
    intro j
    let m : Fin (3 * r) := ⟨2 * r + j.val, by have := j.isLt; omega⟩
    have hfilt : (Finset.univ.filter fun o : Fin s => indB o (Fin.last k) j = true ∧ isYn o = true) =
        (Finset.univ.filter fun o : Fin s => blk o = some m) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, indB, isAct, isYn, leafOf,
        Fin.val_last, Nat.sub_self, pow_zero, Nat.div_one, Bool.and_eq_true, decide_eq_true_eq]
      cases hm : blk o with
      | none => simp
      | some m' =>
        simp only [Option.isSome_some, true_and, Option.some.injEq]
        constructor
        · rintro ⟨hmod, hdiv⟩
          apply Fin.ext; dsimp [m]
          have hdiv' : m'.val / r = 2 := of_decide_eq_true hdiv
          have hdm := Nat.div_add_mod m'.val r
          rw [hdiv', ← hmod] at hdm; linarith
        · rintro rfl; dsimp [m]
          have h1 : (2 * r + j.val) % r = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have h2 : (2 * r + j.val) / r = 2 := by
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
          exact ⟨h1.symm, decide_eq_true h2⟩
    rw [hfilt, hblk_card m]
    dsimp [wNat, m]
    have h1 : (2 * r + j.val) % r = j.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have h2 : (2 * r + j.val) / r = 2 := by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    have hf : (⟨(2 * r + j.val) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = j := Fin.ext h1
    rw [h2, ite_eq_right (by decide), ite_eq_right (by decide), hf]
  -- Count of `rot o < L` and `L ≤ rot o < 2 * L` whenever `2 * L ≤ s`!
  have hcnt_rot_lt : ∀ L : ℕ, L ≤ s → (Finset.univ.filter fun o : Fin s => rot o < L).card = L := by
    intro L hL
    let eRot : Fin s ≃ Fin s := Equiv.ofBijective (fun o : Fin s => ⟨rot o, Nat.mod_lt _ hs_pos⟩) hrot_bij
    have h1 : (Finset.univ.filter fun o : Fin s => rot o < L).card =
        (Finset.univ.filter fun y : Fin s => y.val < L).card := by
      refine Finset.card_bij (fun o _ => eRot o) ?_ ?_ ?_
      · intro o ho; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ho).2⟩
      · intro o1 _ o2 _ h; exact eRot.injective h
      · intro y hy; exact ⟨eRot.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [show rot (eRot.symm y) = (eRot (eRot.symm y)).val from rfl, eRot.apply_symm_apply]
          exact (Finset.mem_filter.1 hy).2⟩, eRot.apply_symm_apply y⟩
    rw [h1]
    have h2 : (Finset.univ.filter fun y : Fin s => y.val < L).card = (Finset.range L).card := by
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_range.2 (Finset.mem_filter.1 hy).2
      · intro y1 _ y2 _ h; exact Fin.ext h
      · intro t ht; exact ⟨⟨t, lt_of_lt_of_le (Finset.mem_range.1 ht) hL⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ht⟩, rfl⟩
    rw [h2, Finset.card_range]
  have hcnt_rot_mid : ∀ L : ℕ, 2 * L ≤ s →
      (Finset.univ.filter fun o : Fin s => L ≤ rot o ∧ rot o < 2 * L).card = L := by
    intro L h2L
    have hsplit : (Finset.univ.filter fun o : Fin s => rot o < 2 * L) =
        (Finset.univ.filter fun o : Fin s => rot o < L) ∪
        (Finset.univ.filter fun o : Fin s => L ≤ rot o ∧ rot o < 2 * L) := by
      ext o; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint (Finset.univ.filter fun o : Fin s => rot o < L)
        (Finset.univ.filter fun o : Fin s => L ≤ rot o ∧ rot o < 2 * L) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [← hsplit, hcnt_rot_lt (2 * L) h2L, hcnt_rot_lt L (by omega)] at hcard
    omega
  -- Pointwise Walsh sums via `walshOk_decode`!
  -- Using `walshOk_decode k hk (hok o)` summed over `o : Fin s` gives the EXACT `ℝ`-identities
  -- `count(P_i) - count(N_i) = P i - N i` and `count(Q_i) - count(T_i) = Q i - T i`, AND
  -- `count(Ypos_i) + count(N_i) = count(Yneg_i) + count(P_i)`, etc.!
  have hcnt_leaf : ∀ i : Fin r,
      (Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLLeafLHS) = true).card =
      (Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLLeafRHS) = true).card := by
    intro i
    have hnot : ¬ ((Fin.last k).val < k) := by simp
    -- Cast to `ℝ` via `walshOk_decode`!
    have hsum_R : ∀ w : WW k,
        ((Finset.univ.filter fun o : Fin s => σ o w = true).card : ℝ) =
        ∑ o : Fin s, (if σ o w = true then (1 : ℝ) else 0) := fun w => by
      rw [Finset.card_filter]; simp
    have hPN_sum : ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sMPN1) = true).card : ℝ) -
        ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sMPN3) = true).card : ℝ) =
        (P (addrOf i) : ℝ) - (N (addrOf i) : ℝ) := by
      rw [hsum_R (.lower (Fin.last k) i, sMPN1), hsum_R (.lower (Fin.last k) i, sMPN3), ← Finset.sum_sub_distrib]
      have h1 : ∑ o : Fin s, ((if σ o (.lower (Fin.last k) i, sMPN1) = true then (1 : ℝ) else 0) -
            (if σ o (.lower (Fin.last k) i, sMPN3) = true then (1 : ℝ) else 0)) =
          ∑ o : Fin s, ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) *
            (if σ o (.upper (Fin.last k) j, sMX3) = true then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun o _ => (walshOk_decode k hk (hok o)).2.1 i
      rw [h1, Finset.sum_comm]
      have h2 : ∑ j : Fin r, ∑ o : Fin s, (W (addrOf i) (addrOf j) : ℝ) *
            (if σ o (.upper (Fin.last k) j, sMX3) = true then (1 : ℝ) else 0) =
          ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) * (X (addrOf j) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← hsum_R (.upper (Fin.last k) j, sMX3)]
        have hX_eq : (Finset.univ.filter fun o : Fin s => σ o (.upper (Fin.last k) j, sMX3) = true).card =
            (X (addrOf j)).toNat := by
          simpa [σ, hnot, Bool.and_eq_true] using hcnt_X j
        rw [hX_eq]
        have hnn := (hbounds (addrOf j)).1
        have : (((X (addrOf j)).toNat : ℕ) : ℝ) = (X (addrOf j) : ℝ) := by
          have : ((X (addrOf j)).toNat : ℤ) = X (addrOf j) := Int.toNat_of_nonneg hnn
          exact_mod_cast this
        rw [this]
      rw [h2]
      have hcomp : ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) * (X (addrOf j) : ℝ) =
          ∑ a : Addr k, (W (addrOf i) a : ℝ) * (X a : ℝ) :=
        Equiv.sum_comp eAddr (fun a => (W (addrOf i) a : ℝ) * (X a : ℝ))
      rw [hcomp]
      have hp := hPN_eq (addrOf i)
      have hpR : ((P (addrOf i) - N (addrOf i) : ℤ) : ℝ) = ((∑ j : Addr k, W (addrOf i) j * X j : ℤ) : ℝ) := by rw [hp]
      push_cast at hpR; exact hpR.symm
    -- Now use disjointness of `sLLeafLHS = sLYp ⊔ sMPN3` and `sLLeafRHS = sLYn ⊔ sMPN1`!
    have hdisj_card : ∀ (w1 w2 w3 : WW k),
        (∀ o, ¬ (σ o w1 = true ∧ σ o w2 = true) ∧ σ o w3 = (σ o w1 || σ o w2)) →
        (Finset.univ.filter fun o : Fin s => σ o w3 = true).card =
        (Finset.univ.filter fun o : Fin s => σ o w1 = true).card +
        (Finset.univ.filter fun o : Fin s => σ o w2 = true).card := by
      intro w1 w2 w3 h
      have hu : (Finset.univ.filter fun o : Fin s => σ o w3 = true) =
          (Finset.univ.filter fun o : Fin s => σ o w1 = true) ∪
          (Finset.univ.filter fun o : Fin s => σ o w2 = true) := by
        ext o; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, (h o).2, Bool.or_eq_true]
      rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun o _ h1 h2 => (h o).1 ⟨h1, h2⟩)]
    have hLHS := hdisj_card (.lower (Fin.last k) i, sLYp) (.lower (Fin.last k) i, sMPN3)
      (.lower (Fin.last k) i, sLLeafLHS) fun o => let hd := (walshOk_decode k hk (hok o)).1 i; ⟨hd.1, hd.2.1⟩
    have hRHS := hdisj_card (.lower (Fin.last k) i, sLYn) (.lower (Fin.last k) i, sMPN1)
      (.lower (Fin.last k) i, sLLeafRHS) fun o => let hd := (walshOk_decode k hk (hok o)).1 i; ⟨hd.2.2.1, hd.2.2.2.1⟩
    have hYp_c : (Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLYp) = true).card =
        (Yp (addrOf i)).toNat := by simpa [σ, hnot, Bool.and_eq_true] using hcnt_Yp i
    have hYn_c : (Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLYn) = true).card =
        (Yn (addrOf i)).toNat := by simpa [σ, hnot, Bool.and_eq_true] using hcnt_Yn i
    have hYpR : (((Yp (addrOf i)).toNat : ℕ) : ℝ) = (Yp (addrOf i) : ℝ) := by
      have := Int.toNat_of_nonneg (hbounds (addrOf i)).2.2.1; exact_mod_cast this
    have hYnR : (((Yn (addrOf i)).toNat : ℕ) : ℝ) = (Yn (addrOf i) : ℝ) := by
      have := Int.toNat_of_nonneg (hbounds (addrOf i)).2.2.2.2.1; exact_mod_cast this
    have hleR : (Yp (addrOf i) : ℝ) + (N (addrOf i) : ℝ) = (Yn (addrOf i) : ℝ) + (P (addrOf i) : ℝ) := by
      exact_mod_cast hleaf_eq (addrOf i)
    have hEqR : ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLLeafLHS) = true).card : ℝ) =
        ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLLeafRHS) = true).card : ℝ) := by
      rw [hLHS, hRHS, hYp_c, hYn_c]; push_cast; rw [hYpR, hYnR]; linarith
    exact_mod_cast hEqR
  have hcnt_QT : ∀ i : Fin r,
      ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLQ) = true).card : ℝ) -
      ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) i, sLT) = true).card : ℝ) =
      (Q (addrOf i) : ℝ) - (T (addrOf i) : ℝ) := by
    intro i
    have hnot : ¬ ((Fin.last k).val < k) := by simp
    have hsum_R : ∀ w : WW k,
        ((Finset.univ.filter fun o : Fin s => σ o w = true).card : ℝ) =
        ∑ o : Fin s, (if σ o w = true then (1 : ℝ) else 0) := fun w => by
      rw [Finset.card_filter]; simp
    rw [hsum_R (.lower (Fin.last k) i, sLQ), hsum_R (.lower (Fin.last k) i, sLT), ← Finset.sum_sub_distrib]
    have h1 : ∑ o : Fin s, ((if σ o (.lower (Fin.last k) i, sLQ) = true then (1 : ℝ) else 0) -
          (if σ o (.lower (Fin.last k) i, sLT) = true then (1 : ℝ) else 0)) =
        ∑ o : Fin s, ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) *
          ((if σ o (.upper (Fin.last k) j, sMYp3) = true then (1 : ℝ) else 0) -
           (if σ o (.upper (Fin.last k) j, sMYn3) = true then (1 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun o _ => (walshOk_decode k hk (hok o)).2.2.1 i
    rw [h1, Finset.sum_comm]
    have h2 : ∑ j : Fin r, ∑ o : Fin s, (W (addrOf i) (addrOf j) : ℝ) *
          ((if σ o (.upper (Fin.last k) j, sMYp3) = true then (1 : ℝ) else 0) -
           (if σ o (.upper (Fin.last k) j, sMYn3) = true then (1 : ℝ) else 0)) =
        ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) * ((Yp (addrOf j) : ℝ) - (Yn (addrOf j) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hsum_R (.upper (Fin.last k) j, sMYp3),
          ← hsum_R (.upper (Fin.last k) j, sMYn3)]
      have hYp_eq : (Finset.univ.filter fun o : Fin s => σ o (.upper (Fin.last k) j, sMYp3) = true).card =
          (Yp (addrOf j)).toNat := by simpa [σ, hnot, Bool.and_eq_true] using hcnt_Yp j
      have hYn_eq : (Finset.univ.filter fun o : Fin s => σ o (.upper (Fin.last k) j, sMYn3) = true).card =
          (Yn (addrOf j)).toNat := by simpa [σ, hnot, Bool.and_eq_true] using hcnt_Yn j
      rw [hYp_eq, hYn_eq]
      have hYpR : (((Yp (addrOf j)).toNat : ℕ) : ℝ) = (Yp (addrOf j) : ℝ) := by
        have := Int.toNat_of_nonneg (hbounds (addrOf j)).2.2.1; exact_mod_cast this
      have hYnR : (((Yn (addrOf j)).toNat : ℕ) : ℝ) = (Yn (addrOf j) : ℝ) := by
        have := Int.toNat_of_nonneg (hbounds (addrOf j)).2.2.2.2.1; exact_mod_cast this
      rw [hYpR, hYnR]
    rw [h2]
    have hcomp : ∑ j : Fin r, (W (addrOf i) (addrOf j) : ℝ) * ((Yp (addrOf j) : ℝ) - (Yn (addrOf j) : ℝ)) =
        ∑ a : Addr k, (W (addrOf i) a : ℝ) * ((Yp a : ℝ) - (Yn a : ℝ)) :=
      Equiv.sum_comp eAddr (fun a => (W (addrOf i) a : ℝ) * ((Yp a : ℝ) - (Yn a : ℝ)))
    rw [hcomp]
    have hq := hQT_eq (addrOf i)
    have hqR : ((Q (addrOf i) - T (addrOf i) : ℤ) : ℝ) =
        ((∑ j : Addr k, W (addrOf i) j * (Yp j - Yn j) : ℤ) : ℝ) := by rw [hq]
    push_cast at hqR; exact hqR.symm
  -- Step 3: Verify `hc : ∀ e : WE k, count (eqn e).1 = count (eqn e).2`!
  have hc : ∀ e : WE k,
      (Finset.univ.filter fun o : Fin s => σ o ((walshHostedSys k hk).sys.eqn e).1 = true).card =
      (Finset.univ.filter fun o : Fin s => σ o ((walshHostedSys k hk).sys.eqn e).2 = true).card := by
    rintro ⟨u, slot⟩
    have hnot_last : ¬ ((Fin.last k).val < k) := by simp
    cases u with
    | lower d a =>
      by_cases hdeq : d.val = k
      · have hdlast : d = Fin.last k := Fin.ext (by simp [hdeq])
        subst hdlast
        rcases slot with ⟨sv, hsv⟩; interval_cases sv <;>
          (dsimp [walshHostedSys, walshEqn]; simp only [↓reduceIte])
        · exact hcnt_leaf a
        · split_ifs with ha_rng
          · -- `1 ≤ a.val ≤ 2^k - 2`: `count(sLShiftLHS) = count(sLQ)`!
            have hdisj_card : ∀ (w1 w2 w3 : WW k),
                (∀ o, ¬ (σ o w1 = true ∧ σ o w2 = true) ∧ σ o w3 = (σ o w1 || σ o w2)) →
                (Finset.univ.filter fun o : Fin s => σ o w3 = true).card =
                (Finset.univ.filter fun o : Fin s => σ o w1 = true).card +
                (Finset.univ.filter fun o : Fin s => σ o w2 = true).card := by
              intro w1 w2 w3 h
              have hu : (Finset.univ.filter fun o : Fin s => σ o w3 = true) =
                  (Finset.univ.filter fun o : Fin s => σ o w1 = true) ∪
                  (Finset.univ.filter fun o : Fin s => σ o w2 = true) := by
                ext o; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, (h o).2, Bool.or_eq_true]
              rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun o _ h1 h2 => (h o).1 ⟨h1, h2⟩)]
            by_cases hmid : a.val ≤ 2 ^ k - 3
            · have ha_lt : a.val + 1 < 2 ^ k := by omega
              have hS := hdisj_card (.upper (Fin.last k) ⟨a.val + 1, ha_lt⟩, sMX3)
                (.lower (Fin.last k) a, sLT) (.lower (Fin.last k) a, sLShiftLHS)
                fun o => (walshOk_decode k hk (hok o)).2.2.2.1 a.val ha_rng.1 hmid
              have hX_c : (Finset.univ.filter fun o : Fin s => σ o (.upper (Fin.last k) ⟨a.val + 1, ha_lt⟩, sMX3) = true).card =
                  (X (addrOf ⟨a.val + 1, ha_lt⟩)).toNat := by
                simpa [σ, hnot_last, Bool.and_eq_true] using hcnt_X ⟨a.val + 1, ha_lt⟩
              have hXR : (((X (addrOf ⟨a.val + 1, ha_lt⟩)).toNat : ℕ) : ℝ) = (X (addrOf ⟨a.val + 1, ha_lt⟩) : ℝ) := by
                have := Int.toNat_of_nonneg (hbounds (addrOf ⟨a.val + 1, ha_lt⟩)).1; exact_mod_cast this
              have hsh := hshift_eq (a.val + 1) (by omega) (by dsimp [r]; omega)
              have hshR : (X (addrOf ⟨a.val + 1, ha_lt⟩) : ℝ) + (T (addrOf a) : ℝ) = (Q (addrOf a) : ℝ) := by
                have hfin : (⟨a.val + 1 - 1, by omega⟩ : Fin (2 ^ k)) = a := Fin.ext (by simp)
                have hsh' : X (addrOf ⟨a.val + 1, ha_lt⟩) + T (addrOf a) = Q (addrOf a) := by
                  simpa [hfin] using hsh
                exact_mod_cast hsh'
              have hEqR : ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) a, sLShiftLHS) = true).card : ℝ) =
                  ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) a, sLQ) = true).card : ℝ) := by
                rw [hS, hX_c]; push_cast; rw [hXR]; linarith [hcnt_QT a]
              exact_mod_cast hEqR
            · have ha_eq : a = ⟨2 ^ k - 2, by have := hr4; change 2 ^ k - 2 < 2 ^ k; omega⟩ := Fin.ext (by dsimp; omega)
              rw [ha_eq]
              let lastIdx : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
              have hS := hdisj_card (.upper (Fin.last k) lastIdx, sUH0)
                (.lower (Fin.last k) ⟨2 ^ k - 2, by omega⟩, sLT)
                (.lower (Fin.last k) ⟨2 ^ k - 2, by omega⟩, sLShiftLHS)
                fun o => (walshOk_decode k hk (hok o)).2.2.2.2.1
              have hH0_c : (Finset.univ.filter fun o : Fin s => σ o (.upper (Fin.last k) lastIdx, sUH0) = true).card =
                  r ^ (r - 2) := by
                have hle_s : doubL 0 ≤ s := by dsimp [doubL]; omega
                simpa [σ, hnot_last, h0B, doubL] using hcnt_rot_lt (doubL 0) hle_s
              have hhr1_val : (h_r1 : ℝ) = (r : ℝ) ^ (r - 2) := by
                have hs_step : (r : ℤ) ^ (r - 1) = (r : ℤ) * (r : ℤ) ^ (r - 2) := by
                  have hsub1 : r - 1 = (r - 2) + 1 := by omega
                  rw [hsub1, pow_succ, mul_comm]
                have hne : (r : ℤ) ≠ 0 := by omega
                have h1 : h_r1 = (r : ℤ) ^ (r - 2) := mul_left_cancel₀ hne (by rw [← hhr_mul, hhr_eq, hs_step])
                rw [h1]; push_cast; rfl
              have htopR : (h_r1 : ℝ) + (T (addrOf ⟨2 ^ k - 2, by omega⟩) : ℝ) =
                  (Q (addrOf ⟨2 ^ k - 2, by omega⟩) : ℝ) := by exact_mod_cast htop_eq
              have hEqR : ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) ⟨2 ^ k - 2, by omega⟩, sLShiftLHS) = true).card : ℝ) =
                  ((Finset.univ.filter fun o : Fin s => σ o (.lower (Fin.last k) ⟨2 ^ k - 2, by omega⟩, sLQ) = true).card : ℝ) := by
                rw [hS, hH0_c]; push_cast; rw [← hhr1_val]
                linarith [hcnt_QT ⟨2 ^ k - 2, by omega⟩]
              exact_mod_cast hEqR
          · rfl
      · dsimp [walshHostedSys, walshEqn]; simp only [hdeq, ↓reduceIte]
    | doub t =>
      rcases slot with ⟨sv, hsv⟩; interval_cases sv <;> simp only [walshHostedSys, walshEqn]
      · have h2L : 2 * doubL t.val ≤ s := by
          dsimp [doubL]; rw [hs_def]
          have h1 : 2 * 2 ^ t.val ≤ r := by
            have : 2 * 2 ^ t.val = 2 ^ (t.val + 1) := by rw [pow_succ, mul_comm]
            rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have hstep : r ^ (r - 1) = r * r ^ (r - 2) := by
            conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ, mul_comm]
          rw [← mul_assoc, hstep]; exact Nat.mul_le_mul_right _ h1
        have h1 : (Finset.univ.filter fun o : Fin s => σ o (.doub t, sDIn) = true).card = doubL t.val := by
          simpa [σ] using hcnt_rot_lt (doubL t.val) (by omega)
        have h2 : (Finset.univ.filter fun o : Fin s => σ o (.doub t, sDCopy) = true).card = doubL t.val := by
          simpa [σ] using hcnt_rot_mid (doubL t.val) h2L
        rw [h1, h2]
    | upper _ _ => rfl
    | archUp _ => rfl
    | archLow _ => rfl
  -- Step 4: Lift via `localGraph_lift_int` and check `intEvent = 1`!
  obtain ⟨l, hl⟩ := localGraph_lift_int (walshHostedSys k hk) v₀ σ hok hc
  refine ⟨l, ?_⟩
  rw [hl (v₀, sMX3)]
  have hnot_last : ¬ ((Fin.last k).val < k) := by simp
  have h1 : (Finset.univ.filter fun o : Fin s => σ o (v₀, sMX3) = true).card =
      (X (addrOf ⟨1, by omega⟩)).toNat := by
    simpa [σ, v₀, hnot_last, Bool.and_eq_true] using hcnt_X ⟨1, by omega⟩
  rw [h1, hX1]; rfl

/-! ### Part 5: End-to-End Straight-Line Planar Degree-`4` Superexponential Theorem -/

/-- Explicit linear constant `C_walsh` for the vertex count of the planar degree-`4` Walsh family:
`|V(H_k)| ≤ C_walsh * 2 ^ k` for every `k ≥ 2`! -/
def C_walsh : ℕ := 7 * (1 + 7 * 3100) * (774 + 29 * ((5 + 1) * 258 ^ 2) ^ 2)

/-- Generic scale-`s` integral lifting across `delEdge (planarizeGraph Dplus) (.orig a) (.orig b)`
when `(a, b)` is a non-edge of `G` that is uncrossed in `Dplus : GeneralDrawing (G ⊔ edge a b)`! -/
private lemma delEdge_planarizeGraph_lift_int {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a b : V)
    (Dplus : GeneralDrawing (G ⊔ edge a b))
    (hveto_unc : ∀ e : DirEdge (G ⊔ edge a b), ({e.1.1, e.1.2} : Finset V) = {a, b} →
      (edgeCrossings Dplus e).card = 0)
    (htri : ∀ v : V, ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    {s : ℕ} (hs : 1 ≤ s) (fInt : IntColoring G 3 s) :
    ∃ lG0 : IntColoring (delEdge (planarizeGraph Dplus) (.orig a) (.orig b)) 3 s,
      intEvent lG0.w {.orig a} {.orig b} = intEvent fInt.w {a} {b} := by
  classical
  let G0 := delEdge (planarizeGraph Dplus) (.orig a) (.orig b)
  have hnot_veto_adj : ∀ u v : V, (G ⊔ edge a b).Adj u v →
      ¬ ((PlanVert.orig (C := Crossing Dplus) u = PlanVert.orig a ∧
          PlanVert.orig (C := Crossing Dplus) v = PlanVert.orig b) ∨
         (PlanVert.orig (C := Crossing Dplus) u = PlanVert.orig b ∧
          PlanVert.orig (C := Crossing Dplus) v = PlanVert.orig a)) →
      G.Adj u v := by
    intro u v hadj hne
    rcases hadj with h | ⟨hpair, _⟩
    · exact h
    · exfalso
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hpair) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (Or.inl ⟨congrArg PlanVert.orig h1, congrArg PlanVert.orig h2⟩)
      · exact hne (Or.inr ⟨congrArg PlanVert.orig h1, congrArg PlanVert.orig h2⟩)
  have hcrossed_in_G : ∀ e : DirEdge (G ⊔ edge a b),
      0 < (edgeCrossings Dplus e).card → G.Adj e.1.1 e.1.2 := by
    intro e hpos
    rcases e.2.1 with h | ⟨hpair, _⟩
    · exact h
    · exfalso
      have hset : ({e.1.1, e.1.2} : Finset V) = {a, b} := by
        rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hpair) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Finset.pair_comm]
      have h0 : (edgeCrossings Dplus e).card = 0 := by convert hveto_unc e (by convert hset)
      omega
  obtain ⟨T, hT⟩ := unroll_intColoring fInt
  have hT_indep : ∀ τ : Fin (3 * s), G.IsIndepSet (T τ : Set V) := by
    intro τ
    apply fInt.indep (T τ)
    intro h0
    have hpos : 0 < (Finset.univ.filter fun τ' : Fin (3 * s) => T τ' = T τ).card :=
      Finset.card_pos.2 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    rw [hT] at hpos; omega
  have hT_cov : ∀ v : V, (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card = s := by
    intro v
    have hcard_eq : (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card =
        ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), fInt.w I := by
      have hpart : (Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ).card =
          ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I),
            (Finset.univ.filter fun τ : Fin (3 * s) => T τ = I).card := by
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ)
          (t := Finset.univ.filter fun I : Finset V => v ∈ I) (g := T) (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hI).2, h⟩⟩
      rw [hpart]; exact Finset.sum_congr rfl fun I _ => hT I
    rw [hcard_eq]
    obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v
    have hf1 := cov_eq_one_of_tri (IntColoring.toFrac hs fInt) (IntColoring.toFrac_weight hs fInt) hvx hxy hyv
    unfold cov IntColoring.toFrac at hf1; dsimp only at hf1
    rw [← Finset.sum_div] at hf1
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hmul : (∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), (fInt.w I : ℝ)) = s := by
      have := (div_eq_iff hsR.ne').1 hf1; linarith
    exact_mod_cast hmul
  choose triA triB htriA htriAB htriB using htri
  have hex_extX : ∀ c : Crossing Dplus,
      let u1 := c.1.1.1.1
      let u2 := c.1.2.1.1
      ∃ extX : Fin (3 * s) → Fin 6,
        (∀ τ : Fin (3 * s),
          ((0 : Fin 25) ∈ x25Class6 (extX τ) ↔ u1 ∈ T τ) ∧
          ((2 : Fin 25) ∈ x25Class6 (extX τ) ↔ u1 ∈ T τ) ∧
          ((1 : Fin 25) ∈ x25Class6 (extX τ) ↔ u2 ∈ T τ) ∧
          ((3 : Fin 25) ∈ x25Class6 (extX τ) ↔ u2 ∈ T τ)) ∧
        (∀ u : Fin 25, (Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ)).card = s) := by
    intro c
    set u1 := c.1.1.1.1; set u2 := c.1.2.1.1
    let S11 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∈ T τ ∧ u2 ∈ T τ
    let S10 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∈ T τ ∧ u2 ∉ T τ
    let S01 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∉ T τ ∧ u2 ∈ T τ
    let S00 := Finset.univ.filter fun τ : Fin (3 * s) => u1 ∉ T τ ∧ u2 ∉ T τ
    set m := S11.card
    have h11_10 : S11.card + S10.card = s := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2)]
      convert hT_cov u1 using 2; ext τ; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have h11_01 : S11.card + S01.card = s := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1)]
      convert hT_cov u2 using 2; ext τ; simp only [Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have htot : S11.card + S10.card + S01.card + S00.card = 3 * s := by
      have hdisj1 : Disjoint S11 S10 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1.2
      have hdisj2 : Disjoint (S11 ∪ S10) S01 := by
        rw [Finset.disjoint_left]; intro τ h1 h2
        simp only [S11, S10, S01, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        tauto
      have hdisj3 : Disjoint (S11 ∪ S10 ∪ S01) S00 := by
        rw [Finset.disjoint_left]; intro τ h1 h2
        simp only [S11, S10, S01, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        tauto
      rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
        ← Finset.card_union_of_disjoint hdisj3]
      have huniv : S11 ∪ S10 ∪ S01 ∪ S00 = Finset.univ := by
        ext τ; simp only [S11, S10, S01, S00, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; tauto
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hS00 : S00.card = s + m := by omega
    have hm_le : m ≤ s := by omega
    let e00 : { τ : Fin (3 * s) // τ ∈ S00 } ≃ Fin (s + m) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS00]))
    let extX : Fin (3 * s) → Fin 6 := fun τ =>
      if h1 : u1 ∈ T τ then
        if u2 ∈ T τ then 0 else 3
      else if h2 : u2 ∈ T τ then 4
      else
        let idx := (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val
        if idx < m then 1 else if idx < 2 * m then 2 else 5
    have hcard_k : ∀ k : Fin 6,
        (Finset.univ.filter fun τ : Fin (3 * s) => extX τ = k).card =
          match k with
          | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
          | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m := by
      have h00_count : ∀ (a0 b0 : ℕ), a0 ≤ b0 → b0 ≤ s + m →
          (Finset.univ.filter fun τ : Fin (3 * s) =>
            ∃ h : τ ∈ S00, a0 ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < b0).card = b0 - a0 := by
        intro a0 b0 hab0 hbs
        have hbij : (Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, a0 ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < b0).card =
            (Finset.univ.filter fun i : Fin (s + m) => a0 ≤ i.val ∧ i.val < b0).card := by
          refine Finset.card_bij (fun τ hτ => e00 ⟨τ, (Finset.mem_filter.1 hτ).2.choose⟩) ?_ ?_ ?_
          · intro τ hτ
            have hspec := (Finset.mem_filter.1 hτ).2.choose_spec
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec⟩
          · intro τ1 h1 τ2 h2 hEq
            exact congrArg Subtype.val (e00.injective hEq)
          · intro i hi
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨(e00.symm i).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (e00.symm i).2, ?_⟩, ?_⟩
            · simpa using hi'
            · simp
        rw [hbij]
        have hfin : (Finset.univ.filter fun i : Fin (s + m) => a0 ≤ i.val ∧ i.val < b0).card =
            (Finset.Ico a0 b0).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ico.2 (Finset.mem_filter.1 hi).2
          · intro i1 _ i2 _ h; exact Fin.ext h
          · intro n hn
            have hn' := Finset.mem_Ico.1 hn
            exact ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hfin, Nat.card_Ico]
      intro k; fin_cases k
      · show (Finset.univ.filter fun τ => extX τ = 0).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 0) = S11 := by
          ext τ; simp only [extX, S11, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]
      · show (Finset.univ.filter fun τ => extX τ = 1).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 1) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, 0 ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            split_ifs with hlt <;> simp_all
        rw [hEq, h00_count 0 m (Nat.zero_le _) (by omega)]; omega
      · show (Finset.univ.filter fun τ => extX τ = 2).card = m
        have hEq : (Finset.univ.filter fun τ => extX τ = 2) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, m ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < 2 * m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            by_cases hlt1 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < m
            · simp only [hlt1, ↓reduceIte]
              exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => absurd hlt1 (not_lt.2 hge)⟩
            · by_cases hlt2 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < 2 * m
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun _ => ⟨not_lt.1 hlt1, trivial⟩, fun _ => rfl⟩
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => False.elim h⟩
        rw [hEq, h00_count m (2 * m) (by omega) (by omega)]; omega
      · show (Finset.univ.filter fun τ => extX τ = 3).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 3) = S10 := by
          ext τ; simp only [extX, S10, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]; omega
      · show (Finset.univ.filter fun τ => extX τ = 4).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 4) = S01 := by
          ext τ; simp only [extX, S01, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> simp_all
        rw [hEq]; omega
      · show (Finset.univ.filter fun τ => extX τ = 5).card = s - m
        have hEq : (Finset.univ.filter fun τ => extX τ = 5) =
            Finset.univ.filter fun τ : Fin (3 * s) =>
              ∃ h : τ ∈ S00, 2 * m ≤ (e00 ⟨τ, h⟩).val ∧ (e00 ⟨τ, h⟩).val < s + m := by
          ext τ; simp only [extX, S00, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, not_false_eq_true, and_self, exists_true_left]
            by_cases hlt1 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < m
            · simp only [hlt1, ↓reduceIte]
              exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => by omega⟩
            · by_cases hlt2 : (e00 ⟨τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩).val < 2 * m
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun h => absurd h (by decide), fun ⟨hge, _⟩ => absurd hlt2 (not_lt.2 hge)⟩
              · simp only [hlt1, hlt2, ↓reduceIte]
                exact ⟨fun _ => ⟨not_lt.1 hlt2, Fin.isLt _⟩, fun _ => rfl⟩
        rw [hEq, h00_count (2 * m) (s + m) (by omega) le_rfl]; omega
    refine ⟨extX, fun τ => ?_, fun u => ?_⟩
    · have ht := x25Class6_terminals (extX τ)
      dsimp only [extX] at ht ⊢
      by_cases h1 : u1 ∈ T τ <;> by_cases h2 : u2 ∈ T τ
      · simp [h1, h2] at ht ⊢; exact ht
      · simp [h1, h2] at ht ⊢; exact ht
      · simp [h1, h2] at ht ⊢; exact ht
      · simp only [h1, h2, ↓reduceIte] at ht ⊢
        split_ifs at ht ⊢ <;> simp_all
    · have hpart : (Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ)).card =
          ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => u ∈ x25Class6 k),
            (Finset.univ.filter fun τ : Fin (3 * s) => extX τ = k).card := by
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX τ))
          (t := Finset.univ.filter fun k : Fin 6 => u ∈ x25Class6 k) (g := extX) (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.1 hk).2, h⟩⟩
      rw [hpart]
      have hsum_k : ∀ v : Fin 25,
          ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => v ∈ x25Class6 k),
            (match k with | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
                          | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m) = s := by
        intro v; rw [Finset.sum_filter]
        have hEq_cnt : (if v ∈ x25Class6 0 then m else 0) + (if v ∈ x25Class6 1 then m else 0) +
            (if v ∈ x25Class6 2 then m else 0) = m := by
          have : ∀ x : Fin 25,
              ((if x ∈ x25Class6 0 then 1 else 0) + (if x ∈ x25Class6 1 then 1 else 0) +
               (if x ∈ x25Class6 2 then 1 else 0) : ℕ) = 1 := by decide
          have hv := this v; split_ifs at hv ⊢ <;> omega
        have hNeq_cnt : (if v ∈ x25Class6 3 then s - m else 0) + (if v ∈ x25Class6 4 then s - m else 0) +
            (if v ∈ x25Class6 5 then s - m else 0) = s - m := by
          have : ∀ x : Fin 25,
              ((if x ∈ x25Class6 3 then 1 else 0) + (if x ∈ x25Class6 4 then 1 else 0) +
               (if x ∈ x25Class6 5 then 1 else 0) : ℕ) = 1 := by decide
          have hv := this v; split_ifs at hv ⊢ <;> omega
        rw [Fin.sum_univ_six]; dsimp only; omega
      calc _ = ∑ k ∈ Finset.univ.filter (fun k : Fin 6 => u ∈ x25Class6 k),
              (match k with | ⟨0, _⟩ => m | ⟨1, _⟩ => m | ⟨2, _⟩ => m
                            | ⟨3, _⟩ => s - m | ⟨4, _⟩ => s - m | ⟨5, _⟩ => s - m) :=
            Finset.sum_congr rfl fun k _ => hcard_k k
        _ = s := hsum_k u
  choose extX hextX_term hextX_cov using hex_extX
  let sideOrig (c : Crossing Dplus) (sd : Fin 2) : V :=
    if sd = 0 then c.1.1.1.1 else c.1.2.1.1
  let T' : Fin (3 * s) → Finset (PlanVert V (Crossing Dplus)) := fun τ =>
    Finset.univ.filter fun p => match p with
      | .orig v => v ∈ T τ
      | .x25 c u => u ∈ x25Class6 (extX c τ)
      | .diam c sd k => (if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)) ∈ T τ
  have hT'_mem : ∀ τ p, p ∈ T' τ ↔ match p with
      | .orig v => v ∈ T τ
      | .x25 c u => u ∈ x25Class6 (extX c τ)
      | .diam c sd k => (if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)) ∈ T τ := by
    intro τ p; simp [T']
  have hT'_indep : ∀ τ : Fin (3 * s), G0.IsIndepSet (T' τ : Set (PlanVert V (Crossing Dplus))) := by
    intro τ x hx y hy _ hadj
    rcases hadj with ⟨hplus, hnot_ab⟩
    rw [Finset.mem_coe, hT'_mem] at hx hy
    have hnoG : ∀ u v : V, G.Adj u v → ¬ (u ∈ T τ ∧ v ∈ T τ) := fun u v huv ⟨hu, hv⟩ =>
      hT_indep τ (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) (G.ne_of_adj huv) huv
    have hseg_start_iff : ∀ (e : DirEdge (G ⊔ edge a b)) (j : Fin (edgeCrossings Dplus e).card),
        segStart Dplus e j ∈ T' τ ↔ e.1.1 ∈ T τ := by
      intro e j; rw [hT'_mem]; unfold segStart; split_ifs with hj0
      · exact Iff.rfl
      · set prev := (ordC Dplus e ⟨j.val - 1, by omega⟩).1
        have hprev_mem : prev ∈ edgeCrossings Dplus e := (ordC Dplus e ⟨j.val - 1, by omega⟩).2
        have hp_or : prev.1.1 = e ∨ prev.1.2 = e := (Finset.mem_filter.1 hprev_mem).2
        unfold sideOn outPort; dsimp only
        split_ifs with h1
        · have ht := (hextX_term prev τ).2.1; rw [h1] at ht; exact ht
        · have h2 : prev.1.2 = e := hp_or.resolve_left h1
          have ht := (hextX_term prev τ).2.2.2; rw [h2] at ht; exact ht
    have hseg_end_iff : ∀ (e : DirEdge (G ⊔ edge a b)) (j : Fin (edgeCrossings Dplus e).card),
        segEnd Dplus e j ∈ T' τ ↔ e.1.1 ∈ T τ := by
      intro e j; rw [hT'_mem]; unfold segEnd
      set cur := (ordC Dplus e j).1
      have hcur_mem : cur ∈ edgeCrossings Dplus e := (ordC Dplus e j).2
      have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 hcur_mem).2
      unfold sideOn inPort; dsimp only
      split_ifs with h1
      · have ht := (hextX_term cur τ).1; rw [h1] at ht; exact ht
      · have h2 : cur.1.2 = e := hc_or.resolve_left h1
        have ht := (hextX_term cur τ).2.2.1; rw [h2] at ht; exact ht
    have hside_eq : ∀ (e : DirEdge (G ⊔ edge a b)) (j : Fin (edgeCrossings Dplus e).card),
        sideOrig (ordC Dplus e j).1 (sideOn e (ordC Dplus e j).1) = e.1.1 := by
      intro e j
      set cur := (ordC Dplus e j).1
      have hcur_mem : cur ∈ edgeCrossings Dplus e := (ordC Dplus e j).2
      have hc_or : cur.1.1 = e ∨ cur.1.2 = e := (Finset.mem_filter.1 hcur_mem).2
      unfold sideOrig sideOn
      by_cases h1 : cur.1.1 = e
      · simp [h1]
      · have h2 : cur.1.2 = e := hc_or.resolve_left h1
        simp [h1, h2]
    have hdir_no : ∀ p q, PlanDirAdj Dplus p q →
        ¬ ((p = .orig a ∧ q = .orig b) ∨ (p = .orig b ∧ q = .orig a)) →
        p ∈ T' τ → q ∈ T' τ → False := by
      rintro p q (⟨c, u, w, rfl, rfl, hadjX⟩ | ⟨e, _, rfl, rfl⟩ | ⟨e, j, hcase⟩ | ⟨e, hm, rfl, rfl⟩) hne ha hb
      · rw [hT'_mem] at ha hb
        exact x25Class6_indep (extX c τ) (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb)
          (x25Graph.ne_of_adj hadjX) hadjX
      · rw [hT'_mem] at ha hb
        exact hnoG _ _ (hnot_veto_adj _ _ e.2.1 hne) ⟨ha, hb⟩
      · have hso := hside_eq e j
        rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
        · have h1 := (hseg_start_iff e j).1 ha; rw [hT'_mem] at hb; dsimp only at hb; rw [hso] at hb
          simp only [↓reduceIte] at hb; exact hnoG _ _ (htriA e.1.1) ⟨h1, hb⟩
        · have h1 := (hseg_start_iff e j).1 ha; rw [hT'_mem] at hb; dsimp only at hb; rw [hso] at hb
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hb
          exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h1, hb⟩
        · rw [hT'_mem] at ha hb; dsimp only at ha hb; rw [hso] at ha hb
          simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at ha hb
          exact hnoG _ _ (htriAB e.1.1) ⟨ha, hb⟩
        · have h2 := (hseg_end_iff e j).1 hb; rw [hT'_mem] at ha; dsimp only at ha; rw [hso] at ha
          simp only [↓reduceIte] at ha; exact hnoG _ _ (htriA e.1.1) ⟨h2, ha⟩
        · have h2 := (hseg_end_iff e j).1 hb; rw [hT'_mem] at ha; dsimp only at ha; rw [hso] at ha
          simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at ha
          exact hnoG _ _ (G.symm.symm _ _ (htriB e.1.1)) ⟨h2, ha⟩
      · set last := (ordC Dplus e ⟨(edgeCrossings Dplus e).card - 1, by omega⟩).1
        have hlast_mem : last ∈ edgeCrossings Dplus e := (ordC Dplus e ⟨(edgeCrossings Dplus e).card - 1, by omega⟩).2
        have hl_or : last.1.1 = e ∨ last.1.2 = e := (Finset.mem_filter.1 hlast_mem).2
        rw [hT'_mem] at ha hb
        have he1 : e.1.1 ∈ T τ := by
          unfold sideOn outPort at ha; dsimp only at ha; split_ifs at ha with h1
          · have hterm := (hextX_term last τ).2.1; rw [h1] at hterm; exact hterm.1 ha
          · have h2 : last.1.2 = e := hl_or.resolve_left h1
            have hterm := (hextX_term last τ).2.2.2; rw [h2] at hterm; exact hterm.1 ha
        exact hnoG _ _ (hcrossed_in_G e hm) ⟨he1, hb⟩
    rcases hplus with h1 | h2
    · exact hdir_no x y h1 hnot_ab ((hT'_mem τ x).2 hx) ((hT'_mem τ y).2 hy)
    · exact hdir_no y x h2 (fun h => hnot_ab (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)))
        ((hT'_mem τ y).2 hy) ((hT'_mem τ x).2 hx)
  let w' : Finset (PlanVert V (Crossing Dplus)) → ℕ := fun J =>
    (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card
  let lG0 : IntColoring G0 3 s := {
    w := w'
    indep := fun J hJ => by
      have hpos : 0 < (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card := Nat.pos_of_ne_zero hJ
      obtain ⟨τ, hτ⟩ := Finset.card_pos.1 hpos
      exact (Finset.mem_filter.1 hτ).2 ▸ hT'_indep τ
    total := by
      dsimp only [w']
      have h1 : (∑ J : Finset (PlanVert V (Crossing Dplus)),
          (Finset.univ.filter fun τ : Fin (3 * s) => T' τ = J).card) =
          (Finset.univ : Finset (Fin (3 * s))).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := T') (f := fun _ => 1)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.card_eq_sum_ones]
      rw [h1, Finset.card_univ, Fintype.card_fin]
    cover := fun p => by
      have hcov : (∑ J ∈ Finset.univ.filter (fun J => p ∈ J), w' J) =
          (Finset.univ.filter fun τ : Fin (3 * s) => p ∈ T' τ).card := by
        dsimp only [w']
        rw [Finset.card_eq_sum_ones]
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun τ : Fin (3 * s) => p ∈ T' τ)
          (t := Finset.univ.filter fun J => p ∈ J) (g := T') (f := fun _ => 1)
          (fun τ hτ => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hτ).2⟩)
        rw [← hfib]
        refine Finset.sum_congr rfl fun J hJ => ?_
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.1 hJ).2, h⟩, fun h => h.2⟩
      rw [hcov]
      cases p with
      | orig v =>
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.orig v ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => v ∈ T τ := by
          ext τ; simp [hT'_mem]
        rw [hEq, hT_cov v]
      | x25 c u =>
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.x25 c u ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => u ∈ x25Class6 (extX c τ) := by
          ext τ; simp [hT'_mem]
        rw [hEq, hextX_cov c u]
      | diam c sd k =>
        let v0 := if k = 0 then triA (sideOrig c sd) else triB (sideOrig c sd)
        have hEq : (Finset.univ.filter fun τ : Fin (3 * s) => PlanVert.diam c sd k ∈ T' τ) =
            Finset.univ.filter fun τ : Fin (3 * s) => v0 ∈ T τ := by
          ext τ; simp [hT'_mem, v0]
        rw [hEq, hT_cov v0] }
  refine ⟨lG0, ?_⟩
  have hL : intEvent lG0.w {.orig a} {.orig b} =
      (Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ).card := by
    unfold intEvent; dsimp only [lG0, w']
    rw [Finset.card_eq_sum_ones]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ)
      (t := Finset.univ.filter fun J => MeetsBoth {.orig a} {.orig b} J)
      (g := T') (f := fun _ => 1)
      (fun τ hτ => by
        have ⟨ha, hb⟩ := (Finset.mem_filter.1 hτ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨.orig a, Finset.mem_inter.2 ⟨(hT'_mem τ _).2 ha, Finset.mem_singleton_self _⟩⟩,
          ⟨.orig b, Finset.mem_inter.2 ⟨(hT'_mem τ _).2 hb, Finset.mem_singleton_self _⟩⟩⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      have hmb := (Finset.mem_filter.1 hJ).2
      simp only [MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right] at hmb
      exact ⟨⟨(hT'_mem τ _).1 (hEq.symm ▸ hmb.1), (hT'_mem τ _).1 (hEq.symm ▸ hmb.2)⟩, hEq⟩
    · intro h; exact h.2
  have hR : intEvent fInt.w {a} {b} =
      (Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ).card := by
    unfold intEvent
    rw [Finset.card_eq_sum_ones]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun τ : Fin (3 * s) => a ∈ T τ ∧ b ∈ T τ)
      (t := Finset.univ.filter fun I => MeetsBoth {a} {b} I)
      (g := T) (f := fun _ => 1)
      (fun τ hτ => by
        have ⟨ha, hb⟩ := (Finset.mem_filter.1 hτ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ⟨a, Finset.mem_inter.2 ⟨ha, Finset.mem_singleton_self _⟩⟩,
          ⟨b, Finset.mem_inter.2 ⟨hb, Finset.mem_singleton_self _⟩⟩⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [← hT I, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      have hmb := (Finset.mem_filter.1 hI).2
      simp only [MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right] at hmb
      exact ⟨⟨hEq.symm ▸ hmb.1, hEq.symm ▸ hmb.2⟩, hEq⟩
    · intro h; exact h.2
  exact hL.trans hR.symm

/-- Generic soundness of `delEdge (planarizeGraph Dplus) (.orig a) (.orig b)` back to `G`! -/
private lemma delEdge_planarizeGraph_sound {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (a b : V) (hnadj : ¬ G.Adj a b)
    (Dplus : GeneralDrawing (G ⊔ edge a b))
    (f0 : FracColoring (delEdge (planarizeGraph Dplus) (.orig a) (.orig b))) (hf0 : f0.weight = 3) :
    ∃ fG : FracColoring G, fG.weight = 3 ∧
      eventMass fG.w {a} {b} = eventMass f0.w {.orig a} {.orig b} := by
  classical
  let G0 := delEdge (planarizeGraph Dplus) (.orig a) (.orig b)
  let res : Finset (PlanVert V (Crossing Dplus)) → Finset V := fun J =>
    Finset.univ.filter fun v : V => PlanVert.orig v ∈ J
  have hres_mem : ∀ J v, v ∈ res J ↔ PlanVert.orig v ∈ J := fun J v => by simp [res]
  let gw : Finset V → ℝ := fun I => ∑ J ∈ Finset.univ.filter (fun J => res J = I), f0.w J
  let hX25_hom : ∀ c : Crossing Dplus, x25Graph →g G0 := fun c =>
    ⟨fun u => .x25 c u, fun h => ⟨Or.inl (Or.inl ⟨c, _, _, rfl, rfl, h⟩), by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> cases h1⟩⟩
  have hind : ∀ J : Finset (PlanVert V (Crossing Dplus)), 0 < f0.w J → G.IsIndepSet (res J : Set V) := by
    intro J hJ
    have hJind : G0.IsIndepSet (J : Set (PlanVert V (Crossing Dplus))) := by
      by_contra hn; exact (ne_of_gt hJ) (f0.indep J hn)
    have hJne : f0.w J ≠ 0 := ne_of_gt hJ
    intro u hu v hv huv hadj
    rw [Finset.mem_coe, hres_mem] at hu hv
    have hex_e : ∃ e : DirEdge (G ⊔ edge a b),
        G.Adj e.1.1 e.1.2 ∧ PlanVert.orig e.1.1 ∈ J ∧ PlanVert.orig e.1.2 ∈ J := by
      rcases lt_or_gt_of_ne (fun h => huv ((vRank V).injective (Fin.ext h))) with hlt | hgt
      · exact ⟨⟨(u, v), Or.inl hadj, hlt⟩, hadj, hu, hv⟩
      · exact ⟨⟨(v, u), Or.inl (G.symm.symm _ _ hadj), hgt⟩, G.symm.symm _ _ hadj, hv, hu⟩
    obtain ⟨e, he_G, hu1, hu2⟩ := hex_e
    by_cases hm0 : (edgeCrossings Dplus e).card = 0
    · have hnotab : ¬ ((PlanVert.orig (C := Crossing Dplus) e.1.1 = PlanVert.orig a ∧
          PlanVert.orig (C := Crossing Dplus) e.1.2 = PlanVert.orig b) ∨
         (PlanVert.orig (C := Crossing Dplus) e.1.1 = PlanVert.orig b ∧
          PlanVert.orig (C := Crossing Dplus) e.1.2 = PlanVert.orig a)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have h1' := PlanVert.orig.inj h1; have h2' := PlanVert.orig.inj h2
          rw [h1', h2'] at he_G; exact hnadj he_G
        · have h1' := PlanVert.orig.inj h1; have h2' := PlanVert.orig.inj h2
          rw [h1', h2'] at he_G; exact hnadj (G.symm.symm _ _ he_G)
      have hadj' : G0.Adj (.orig e.1.1) (.orig e.1.2) :=
        ⟨Or.inl (Or.inr (Or.inl ⟨e, hm0, rfl, rfl⟩)), hnotab⟩
      exact hJind (Finset.mem_coe.2 hu1) (Finset.mem_coe.2 hu2) (G0.ne_of_adj hadj') hadj'
    · have hm_pos : 0 < (edgeCrossings Dplus e).card := Nat.pos_of_ne_zero hm0
      have hprop : ∀ j : Fin (edgeCrossings Dplus e).card,
          let c := (ordC Dplus e j).1
          .x25 c (outPort (sideOn e c)) ∈ J := by
        intro ⟨j, hj⟩
        induction j with
        | zero =>
          let c := (ordC Dplus e ⟨0, hj⟩).1
          let s := sideOn e c
          have hstart : segStart Dplus e ⟨0, hj⟩ = .orig e.1.1 := by simp [segStart]
          have hdiam : (segStart Dplus e ⟨0, hj⟩ ∈ J ↔ segEnd Dplus e ⟨0, hj⟩ ∈ J) :=
            PlanarExactDyadicEmbed.diamond_sync_graph hf0
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩))), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩))), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
              ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨0, hj⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              J hJne
          have hin : .x25 c (inPort s) ∈ J := hdiam.1 (hstart.symm ▸ hu1)
          have hsync := x25_embed_optimal_sync (hX25_hom c) f0 hf0 hJ
          rcases hs : sideOn e c with ⟨sv, hsv⟩; interval_cases sv
          · have h0 : PlanVert.x25 c 0 ∈ J := by simpa [s, inPort, hs] using hin
            have h2 : PlanVert.x25 c 2 ∈ J := hsync.1.1 h0
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J; simpa [outPort, hs] using h2
          · have h1 : PlanVert.x25 c 1 ∈ J := by simpa [s, inPort, hs] using hin
            have h3 : PlanVert.x25 c 3 ∈ J := hsync.2.1 h1
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J; simpa [outPort, hs] using h3
        | succ j' ih =>
          have hprev := ih (by omega)
          let c := (ordC Dplus e ⟨j' + 1, hj⟩).1
          let s := sideOn e c
          have hstart : segStart Dplus e ⟨j' + 1, hj⟩ =
              .x25 (ordC Dplus e ⟨j', by omega⟩).1 (outPort (sideOn e (ordC Dplus e ⟨j', by omega⟩).1)) := by
            simp [segStart]
          have hdiam : (segStart Dplus e ⟨j' + 1, hj⟩ ∈ J ↔ segEnd Dplus e ⟨j' + 1, hj⟩ ∈ J) :=
            PlanarExactDyadicEmbed.diamond_sync_graph hf0
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩))), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩))), by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> cases h⟩
              ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨e, ⟨j' + 1, hj⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
              J hJne
          have hin : .x25 c (inPort s) ∈ J := hdiam.1 (hstart.symm ▸ hprev)
          have hsync := x25_embed_optimal_sync (hX25_hom c) f0 hf0 hJ
          rcases hs : sideOn e c with ⟨sv, hsv⟩; interval_cases sv
          · have h0 : PlanVert.x25 c 0 ∈ J := by simpa [s, inPort, hs] using hin
            have h2 : PlanVert.x25 c 2 ∈ J := hsync.1.1 h0
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J; simpa [outPort, hs] using h2
          · have h1 : PlanVert.x25 c 1 ∈ J := by simpa [s, inPort, hs] using hin
            have h3 : PlanVert.x25 c 3 ∈ J := hsync.2.1 h1
            change PlanVert.x25 c (outPort (sideOn e c)) ∈ J; simpa [outPort, hs] using h3
      have hlast := hprop ⟨(edgeCrossings Dplus e).card - 1, by omega⟩
      have hadj_fin : G0.Adj
          (.x25 (ordC Dplus e ⟨(edgeCrossings Dplus e).card - 1, by omega⟩).1
            (outPort (sideOn e (ordC Dplus e ⟨(edgeCrossings Dplus e).card - 1, by omega⟩).1)))
          (.orig e.1.2) :=
        ⟨Or.inl (Or.inr (Or.inr (Or.inr ⟨e, hm_pos, rfl, rfl⟩))), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩
      exact hJind (Finset.mem_coe.2 hlast) (Finset.mem_coe.2 hu2) (G0.ne_of_adj hadj_fin) hadj_fin
  let fG : FracColoring G := {
    w := gw
    nonneg := fun I => Finset.sum_nonneg fun J _ => f0.nonneg J
    indep := fun I hI => by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hresJ : res J = I := (Finset.mem_filter.1 hJ).2
      by_contra h0
      have hpos : 0 < f0.w J := lt_of_le_of_ne (f0.nonneg J) (Ne.symm h0)
      exact hI (hresJ ▸ hind J hpos)
    cover := fun v => by
      have hcov : cov gw v = cov f0.w (.orig v) := by
        unfold cov gw
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext J; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨I, hvI, rfl⟩; exact (hres_mem J v).1 hvI
          · intro hvJ; exact ⟨res J, (hres_mem J v).2 hvJ, rfl⟩
        · intro I1 _ I2 _ hne
          exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)
      change 1 ≤ cov gw v; rw [hcov]; exact f0.cover (.orig v) }
  refine ⟨fG, ?_, ?_⟩
  · unfold FracColoring.weight; dsimp only [fG, gw]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f0.w]
    exact hf0
  · unfold eventMass; dsimp only [fG, gw]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext J; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        MeetsBoth, Finset.Nonempty, Finset.mem_inter, Finset.mem_singleton, exists_eq_right]
      constructor
      · rintro ⟨I, ⟨haI, hbI⟩, rfl⟩; exact ⟨(hres_mem J _).1 haI, (hres_mem J _).1 hbI⟩
      · rintro ⟨haJ, hbJ⟩; exact ⟨res J, ⟨(hres_mem J _).2 haJ, (hres_mem J _).2 hbJ⟩, rfl⟩
    · intro I1 _ I2 _ hne
      exact Finset.disjoint_filter.2 fun J _ h1 h2 => hne (h1.symm.trans h2)

/-- **End-to-End Planar Degree-`4` Walsh Family (`Proposition~\ref{walsh-planar}`)**:
for EVERY `k ≥ 2` (`r = 2 ^ k ≥ 4`), composing `localGraph (walshHostedSys k hk)` →
`localGraph_generalDrawing_with_ears` → `planarizeGraph` + `planarizeGraph_with_uncrossed_veto` →
`spreadAll_isPlanar_deg4` produces an explicit straight-line planar degree-`4` graph `H` on
`≤ C_walsh * 2 ^ k` vertices with:
1. `IsPlanar (H ⊔ edge u v)` and `DegLE (H ⊔ edge u v) 4`;
2. `fracChromaticNumber H = 3`;
3. Compulsory event mass `= 1 / r ^ (r - 1)` on every weight-`3` fractional coloring;
4. Scale-`r ^ (r - 1)` integral `3`-coloring of event count `1`! -/
theorem walsh_planar_deg4_exact (k : ℕ) (hk : 2 ≤ k) :
    let r : ℕ := 2 ^ k
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (u v : V),
      u ≠ v ∧ ¬ H.Adj u v ∧
      Fintype.card V ≤ C_walsh * r ∧
      IsPlanar (H ⊔ edge u v) ∧
      PlanarSuperexp.DegLE (H ⊔ edge u v) 4 ∧
      fracChromaticNumber H = 3 ∧
      (∀ f : FracColoring H, f.weight = 3 →
        eventMass f.w {u} {v} = (1 : ℝ) / ((r : ℕ) : ℝ) ^ (r - 1)) ∧
      ∃ fInt : IntColoring H 3 (r ^ (r - 1)), intEvent fInt.w {u} {v} = 1 := by
  intro r
  have hr4 : 4 ≤ r := by
    dsimp [r]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let HS := walshHostedSys k hk
  let G := localGraph HS
  let v₀ : WalshEmbNode k := .upper (Fin.last k) ⟨1, by change 1 < 2 ^ k; omega⟩
  let a : LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3 := (lAnchor v₀, 0)
  let b : LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3 := (lRow (Sum.inl (v₀, sMX3)) false, 1)
  have hab : a ≠ b := by dsimp only [a, b]; intro h; cases h
  have hnadj : ¬ G.Adj a b := by
    dsimp only [a, b]
    rintro (⟨h1, _⟩ | h | h)
    · cases h1
    · rcases h with ⟨_, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨x, f', rr, h1, h2⟩ |
          ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
      · cases h2
      · cases h2
      · cases h2
      · injection h1 with _ hr0; subst hr0; injection h2 with _ hr1; exact absurd hr1 (by decide)
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h1
    · rcases h with ⟨_, _, _, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨_, _, _, h1, _⟩ |
          ⟨_, _, _, h2⟩ | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
      · cases h1
      · cases h1
      · cases h1
      · cases h1
      · cases h2
      · cases h2
      · cases h2
      · cases h2
      · cases h2
  -- Step 1: Ear-augmented `GeneralDrawing` with `O(r)` crossings, uncrossed veto `(a, b)`, uncrossed ears!
  let _ : DecidableRel (walshMacroGraph k).Adj := Classical.decRel _
  have hMdeg : ∀ u : WalshEmbNode k, (walshMacroGraph k).degree u ≤ 5 :=
    (degLE_iff_degree_le (walshMacroGraph k) 5).1 (walshMacroGraph_deg_le_five k)
  obtain ⟨Dplus, hcross_le, hveto_unc, hears_unc⟩ :=
    localGraph_generalDrawing_with_ears (M := walshMacroGraph k) (G := G)
      (walshMacroGraph_isPlanar k) 5 hMdeg (localHost HS) 258
      (fun x y hxy => localGraph_isLocal HS hxy)
      (fun u => le_of_eq (walshHosted_fiber_card k hk u))
      a b hab hnadj rfl
  -- Step 2: Simultaneous `X_{25}` + `δ`-diamond planarization!
  let GplanPlus := planarizeGraph Dplus
  let G0 := delEdge GplanPlus (.orig (.inl a)) (.orig (.inl b))
  have hveto := planarizeGraph_with_uncrossed_veto (G := earGraph G) (.inl a) (.inl b)
    (fun h => hab (Sum.inl.inj h)) (by simpa [earGraph] using hnadj) Dplus hveto_unc
  -- Every vertex of `G0` lies in a triangle!
  have htri0 : ∀ x, ∃ y z, G0.Adj x y ∧ G0.Adj y z ∧ G0.Adj z x := by
    intro x
    cases x with
    | orig p =>
      obtain ⟨q, r', hpq, hqr, hrp, hunc⟩ := hears_unc p
      have hnot_ab : ∀ u1 u2 : EarVert _, (earGraph G).Adj u1 u2 →
          ¬ ((PlanVert.orig (C := Crossing Dplus) u1 = PlanVert.orig (.inl a) ∧
              PlanVert.orig (C := Crossing Dplus) u2 = PlanVert.orig (.inl b)) ∨
             (PlanVert.orig (C := Crossing Dplus) u1 = PlanVert.orig (.inl b) ∧
              PlanVert.orig (C := Crossing Dplus) u2 = PlanVert.orig (.inl a))) := by
        rintro u1 u2 hadj (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact hnadj hadj
        · injection h1 with h1'; injection h2 with h2'; subst h1'; subst h2'; exact hnadj (G.symm.symm _ _ hadj)
      have hedge' : ∀ u1 u2 : EarVert _, (earGraph G).Adj u1 u2 →
          (∀ e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)), ({e.1.1, e.1.2} : Finset _) = {u1, u2} →
            (edgeCrossings Dplus e).card = 0) →
          G0.Adj (.orig u1) (.orig u2) := by
        intro u1 u2 hadj hunc
        refine ⟨?_, hnot_ab u1 u2 hadj⟩
        have hadj' : (earGraph G ⊔ edge (.inl a) (.inl b)).Adj u1 u2 := Or.inl hadj
        have hne : u1 ≠ u2 := (earGraph G).ne_of_adj hadj
        rcases lt_or_gt_of_ne (fun h => hne ((vRank _).injective (Fin.ext h))) with hlt | hgt
        · let e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)) := ⟨(u1, u2), hadj', hlt⟩
          exact Or.inl (Or.inr (Or.inl ⟨e, hunc e rfl, rfl, rfl⟩))
        · let e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)) :=
            ⟨(u2, u1), (earGraph G ⊔ edge (.inl a) (.inl b)).symm.symm _ _ hadj', hgt⟩
          exact Or.inr (Or.inr (Or.inl ⟨e, hunc e (Finset.pair_comm u2 u1), rfl, rfl⟩))
      exact ⟨.orig q, .orig r',
        hedge' p q hpq (fun e he => hunc e (Or.inl he)),
        hedge' q r' hqr (fun e he => hunc e (Or.inr (Or.inl he))),
        hedge' r' p hrp (fun e he => hunc e (Or.inr (Or.inr he)))⟩
    | x25 c i =>
      have hX25_tri : ∀ u : Fin 25, ∃ v w : Fin 25, x25Graph.Adj u v ∧ x25Graph.Adj v w ∧ x25Graph.Adj w u := by decide
      obtain ⟨j, l, h1, h2, h3⟩ := hX25_tri i
      exact ⟨.x25 c j, .x25 c l,
        ⟨Or.inl (Or.inl ⟨c, i, j, rfl, rfl, h1⟩), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
        ⟨Or.inl (Or.inl ⟨c, j, l, rfl, rfl, h2⟩), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
        ⟨Or.inl (Or.inl ⟨c, l, i, rfl, rfl, h3⟩), by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩⟩
    | diam c side b' =>
      let e : DirEdge (earGraph G ⊔ edge (.inl a) (.inl b)) := if side = 0 then c.1.1 else c.1.2
      have hmem : c ∈ edgeCrossings Dplus e := mem_edgeCrossings_of_side Dplus c side
      let j := (ordC Dplus e).symm ⟨c, hmem⟩
      have hj_eq : (ordC Dplus e j).1 = c :=
        congrArg Subtype.val ((ordC Dplus e).apply_symm_apply ⟨c, hmem⟩)
      have hside_eq : sideOn e c = side := by
        rcases side with ⟨sv, hsv⟩; interval_cases sv
        · dsimp [e, sideOn]; simp
        · have hne : c.1.2 ≠ c.1.1 := fun h => c.2.2.1.1 (congrArg (fun x => x.1.1) h.symm)
          have he1 : e = c.1.2 := rfl
          rw [he1]; dsimp [sideOn]; rw [ite_eq_right_iff.2 (fun h => absurd h hne.symm)]
      have h01 : GplanPlus.Adj (.diam c side 0) (.diam c side 1) := by
        have h : GplanPlus.Adj (.diam (ordC Dplus e j).1 (sideOn e (ordC Dplus e j).1) 0)
            (.diam (ordC Dplus e j).1 (sideOn e (ordC Dplus e j).1) 1) :=
          Or.inl (Or.inr (Or.inr (Or.inl ⟨e, j, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))
        simpa [hj_eq, hside_eq] using h
      have h0p : GplanPlus.Adj (.diam c side 0) (.x25 c (inPort side)) := by
        have h : GplanPlus.Adj (.diam (ordC Dplus e j).1 (sideOn e (ordC Dplus e j).1) 0)
            (segEnd Dplus e j) :=
          Or.inl (Or.inr (Or.inr (Or.inl ⟨e, j, Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)⟩)))
        simpa [hj_eq, hside_eq, segEnd] using h
      have h1p : GplanPlus.Adj (.diam c side 1) (.x25 c (inPort side)) := by
        have h : GplanPlus.Adj (.diam (ordC Dplus e j).1 (sideOn e (ordC Dplus e j).1) 1)
            (segEnd Dplus e j) :=
          Or.inl (Or.inr (Or.inr (Or.inl ⟨e, j, Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)⟩)))
        simpa [hj_eq, hside_eq, segEnd] using h
      rcases b' with ⟨bv, hbv⟩; interval_cases bv
      · exact ⟨.diam c side 1, .x25 c (inPort side),
          ⟨h01, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
          ⟨h1p, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
          ⟨GplanPlus.symm.symm _ _ h0p, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩⟩
      · exact ⟨.x25 c (inPort side), .diam c side 0,
          ⟨h1p, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
          ⟨GplanPlus.symm.symm _ _ h0p, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩,
          ⟨h01, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩⟩
  -- Step 3: Spread all high-degree vertices via `spreadAll_isPlanar_deg4`!
  let _ : DecidableRel (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).Adj := Classical.decRel _
  let _ : DecidableRel (earGraph G ⊔ edge (.inl a) (.inl b)).Adj := Classical.decRel _
  let _ : DecidableRel GplanPlus.Adj := Classical.decRel _
  obtain ⟨Vf, hFint, hDec, Hf, af, bf, habf, hnadjf, hchi_ge, hplanf, hdegf, hcardf, ⟨Φ, hΦa, hΦb⟩, hsoundf, _⟩ :=
    @spreadAll_isPlanar_deg4 _ _ (@PlanarCrossoverEmbed.instDecidableEqPlanVert _ _ _ _)
      G0 (.orig (.inl a)) (.orig (.inl b))
      (fun h => hab (Sum.inl.inj (PlanVert.orig.inj h))) hveto.2.2 hveto.2.1 htri0 _
  -- Step 4: Bound `Fintype.card Vf ≤ C_walsh * r`!
  have hG_deg : ∀ x, (earGraph G ⊔ edge (.inl a) (.inl b)).degree x ≤ 1550 := by
    intro x
    cases x with
    | inr vk =>
      rcases vk with ⟨v, t⟩
      have hsub : (earGraph G ⊔ edge (.inl a) (.inl b)).neighborFinset (.inr (v, t)) ⊆
          {Sum.inl v, Sum.inr (v, 0), Sum.inr (v, 1)} := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
        rcases hadj with h | ⟨hpair, _⟩
        · cases y with
          | inl u => dsimp [earGraph] at h; subst h; simp
          | inr uk =>
            rcases uk with ⟨u, t'⟩; dsimp [earGraph] at h; rcases h with ⟨rfl, _⟩
            rcases t' with ⟨tv, htv⟩; interval_cases tv <;> simp
        · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hpair) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      calc (earGraph G ⊔ edge (.inl a) (.inl b)).degree (.inr (v, t))
          = ((earGraph G ⊔ edge (.inl a) (.inl b)).neighborFinset (.inr (v, t))).card := rfl
        _ ≤ ({Sum.inl v, Sum.inr (v, 0), Sum.inr (v, 1)} : Finset (EarVert _)).card := Finset.card_le_card hsub
        _ ≤ 3 := by
            calc ({Sum.inl v, Sum.inr (v, 0), Sum.inr (v, 1)} : Finset (EarVert _)).card
                ≤ ({Sum.inr (v, 0), Sum.inr (v, 1)} : Finset (EarVert _)).card + 1 := Finset.card_insert_le _ _
              _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
              _ = 3 := rfl
        _ ≤ 1550 := by omega
    | inl v =>
      let u := localHost HS v
      let locV := Finset.univ.filter fun w => localHost HS w = u ∨ (walshMacroGraph k).Adj u (localHost HS w)
      have hlocV_card : locV.card ≤ (5 + 1) * 258 := by
        have hsub : locV ⊆ (insert u ((walshMacroGraph k).neighborFinset u)).biUnion
            (fun w => Finset.univ.filter fun z => localHost HS z = w) := by
          intro z hz
          rcases (Finset.mem_filter.1 hz).2 with h | h
          · exact Finset.mem_biUnion.2 ⟨u, Finset.mem_insert_self _ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
          · exact Finset.mem_biUnion.2 ⟨localHost HS z, Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).2 h),
              Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        calc locV.card
            ≤ ∑ w ∈ insert u ((walshMacroGraph k).neighborFinset u),
                (Finset.univ.filter fun z => localHost HS z = w).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ insert u ((walshMacroGraph k).neighborFinset u), 258 :=
              Finset.sum_le_sum fun w _ => le_of_eq (walshHosted_fiber_card k hk w)
          _ = (insert u ((walshMacroGraph k).neighborFinset u)).card * 258 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (5 + 1) * 258 := by
              apply Nat.mul_le_mul_right
              calc (insert u ((walshMacroGraph k).neighborFinset u)).card
                  ≤ ((walshMacroGraph k).neighborFinset u).card + 1 := Finset.card_insert_le _ _
                _ = (walshMacroGraph k).degree u + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
                _ ≤ 5 + 1 := Nat.add_le_add_right (hMdeg u) 1
      have hsub : (earGraph G ⊔ edge (.inl a) (.inl b)).neighborFinset (.inl v) ⊆
          (locV.image Sum.inl) ∪ {Sum.inr (v, 0), Sum.inr (v, 1)} := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).1 hy
        cases y with
        | inl w =>
          apply Finset.mem_union_left
          refine Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rcases hadj with hG | ⟨hpair, _⟩
          · rcases localGraph_isLocal HS hG with h | h
            · exact Or.inl h.symm
            · exact Or.inr h
          · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hpair) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · cases Sum.inl.inj h1; cases Sum.inl.inj h2; left; rfl
            · cases Sum.inl.inj h1; cases Sum.inl.inj h2; left; rfl
        | inr wk =>
          rcases wk with ⟨w, t⟩
          apply Finset.mem_union_right
          have hw : v = w := by
            rcases hadj with h | ⟨hpair, _⟩
            · exact h
            · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hpair) with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
          subst hw; rcases t with ⟨tv, htv⟩; interval_cases tv <;> simp
      calc (earGraph G ⊔ edge (.inl a) (.inl b)).degree (.inl v)
          ≤ ((locV.image Sum.inl) ∪ {Sum.inr (v, 0), Sum.inr (v, 1)}).card := Finset.card_le_card hsub
        _ ≤ (locV.image Sum.inl).card + ({Sum.inr (v, 0), Sum.inr (v, 1)} : Finset (EarVert _)).card := Finset.card_union_le _ _
        _ ≤ locV.card + 2 := Nat.add_le_add Finset.card_image_le Finset.card_le_two
        _ ≤ (5 + 1) * 258 + 2 := Nat.add_le_add_right hlocV_card 2
        _ = 1550 := by norm_num
  have hG0_deg : ∀ x, (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).degree x ≤ 3100 := by
    intro x
    have hnf : (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).neighborFinset x = GplanPlus.neighborFinset x := by
      ext y; simp only [SimpleGraph.mem_neighborFinset]; rw [hveto.1]
    have hdeq : (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).degree x = GplanPlus.degree x := by
      simp only [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
    rw [hdeq]
    have hd := planarizeGraph_degree_le Dplus
    cases x with
    | x25 c i => exact (hd.1 c i).trans (by omega)
    | diam c side b' => exact (hd.2.1 c side b').trans (by omega)
    | orig p =>
      have hhd : GplanPlus.degree (.orig p) ≤ 2 * (earGraph G ⊔ edge (.inl a) (.inl b)).degree p := by
        convert hd.2.2 p
      calc GplanPlus.degree (.orig p)
          ≤ 2 * (earGraph G ⊔ edge (.inl a) (.inl b)).degree p := hhd
        _ ≤ 2 * 1550 := Nat.mul_le_mul_left 2 (by convert hG_deg p)
        _ = 3100 := by norm_num
  have hcard_G : Fintype.card (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3) =
      258 * Fintype.card (WalshEmbNode k) := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)))
      (t := (Finset.univ : Finset (WalshEmbNode k))) (g := localHost HS)
    simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hfib
    rw [← hfib]
    have hcongr : ∑ w : WalshEmbNode k, (Finset.univ.filter fun x => localHost HS x = w).card =
        ∑ _w : WalshEmbNode k, 258 :=
      Finset.sum_congr rfl fun w _ => walshHosted_fiber_card k hk w
    rw [hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hcard_ear : Fintype.card (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) =
      774 * Fintype.card (WalshEmbNode k) := by
    simp only [EarVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hcard_G]; ring
  have hcard_macro : Fintype.card (WalshEmbNode k) ≤ 7 * r := by
    rw [card_walshEmbNode k]
    have hkr : k ≤ r := by dsimp [r]; exact le_of_lt Nat.lt_two_pow_self
    omega
  have hcard_G0 : Fintype.card (PlanVert (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) (Crossing Dplus)) ≤
      (774 + 29 * ((5 + 1) * 258 ^ 2) ^ 2) * Fintype.card (WalshEmbNode k) := by
    rw [planarizeGraph_card Dplus, hcard_ear]
    have hmul := Nat.mul_le_mul_left 29 hcross_le
    calc 774 * Fintype.card (WalshEmbNode k) + 29 * Fintype.card (Crossing Dplus)
        ≤ 774 * Fintype.card (WalshEmbNode k) + 29 * (((5 + 1) * 258 ^ 2) ^ 2 * Fintype.card (WalshEmbNode k)) :=
          Nat.add_le_add_left hmul _
      _ = (774 + 29 * ((5 + 1) * 258 ^ 2) ^ 2) * Fintype.card (WalshEmbNode k) := by ring
  have hcard_Vf : Fintype.card Vf ≤ C_walsh * r := by
    have hsum_deg : ∑ w : PlanVert (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) (Crossing Dplus),
        (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).degree w ≤
        3100 * Fintype.card (PlanVert (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) (Crossing Dplus)) := by
      calc _ ≤ ∑ _w : PlanVert (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) (Crossing Dplus), 3100 :=
            Finset.sum_le_sum fun w _ => hG0_deg w
        _ = 3100 * Fintype.card _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    calc Fintype.card Vf
        ≤ Fintype.card (PlanVert _ (Crossing Dplus)) + 7 * ∑ w, (G0 ⊔ edge (.orig (.inl a)) (.orig (.inl b))).degree w := hcardf
      _ ≤ Fintype.card (PlanVert _ (Crossing Dplus)) + 7 * (3100 * Fintype.card (PlanVert _ (Crossing Dplus))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 7 hsum_deg) _
      _ = (1 + 7 * 3100) * Fintype.card (PlanVert _ (Crossing Dplus)) := by ring
      _ ≤ (1 + 7 * 3100) * ((774 + 29 * ((5 + 1) * 258 ^ 2) ^ 2) * Fintype.card (WalshEmbNode k)) :=
          Nat.mul_le_mul_left _ hcard_G0
      _ ≤ (1 + 7 * 3100) * ((774 + 29 * ((5 + 1) * 258 ^ 2) ^ 2) * (7 * r)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_macro)
      _ = C_walsh * r := by dsimp [C_walsh]; ring
  -- Step 5: Integral completeness & soundness on `Hf` via `delEdge_planarizeGraph_lift_int` & `delEdge_planarizeGraph_sound`!
  obtain ⟨lG, hlG⟩ := walshLocal_integral k hk
  let lEar : IntColoring (earGraph G) 3 (r ^ (r - 1)) :=
    pullbackInt (earProjHom (localGraph_tri_covered HS)) lG
  have hlEar_ev : intEvent lEar.w {.inl a} {.inl b} = 1 := by
    rw [pullbackInt_event]; exact hlG
  have htri_ear : ∀ v : EarVert _, ∃ x y : EarVert _,
      (earGraph G).Adj v x ∧ (earGraph G).Adj x y ∧ (earGraph G).Adj y v := fun v => by
    obtain ⟨x, y, h1, h2, h3, _⟩ := hears_unc v
    exact ⟨x, y, h1, h2, h3⟩
  obtain ⟨lG0, hlG0_ev⟩ := delEdge_planarizeGraph_lift_int (.inl a) (.inl b)
    Dplus hveto_unc htri_ear (one_le_pow₀ (by omega)) lEar
  let _ : DecidableEq (PlanVert (EarVert (LocalTab (WalshEmbNode k) (WW k) (WC k) (WE k) × Fin 3)) (Crossing Dplus)) :=
    PlanarCrossoverEmbed.instDecidableEqPlanVert
  let fInt : IntColoring Hf 3 (r ^ (r - 1)) := pullbackInt Φ lG0
  have hfInt_ev : intEvent fInt.w {af} {bf} = 1 := by
    rw [pullbackInt_event, hΦa, hΦb]
    exact hlG0_ev.trans hlEar_ev
  have hchi_eq : fracChromaticNumber Hf = 3 := by
    apply le_antisymm _ hchi_ge
    have hs1 : 1 ≤ r ^ (r - 1) := one_le_pow₀ (by omega)
    let f0 := IntColoring.toFrac hs1 fInt
    have hle := fracChromaticNumber_le f0
    rwa [IntColoring.toFrac_weight] at hle
  have hcomp : ∀ f : FracColoring Hf, f.weight = 3 →
      eventMass f.w {af} {bf} = (1 : ℝ) / ((r : ℕ) : ℝ) ^ (r - 1) := by
    intro f hf
    obtain ⟨f0, hf0w, hf0ev⟩ := hsoundf f hf
    obtain ⟨fEar, hfEarw, hfEarev⟩ := delEdge_planarizeGraph_sound (G := earGraph G) (.inl a) (.inl b)
      (by simpa [earGraph] using hnadj) Dplus f0 hf0w
    obtain ⟨fG, hfGw, hfGev⟩ := earGraph_sound fEar hfEarw
    have hsound := walshLocal_sound k hk fG hfGw
    have hEq : eventMass f.w {af} {bf} = 1 / ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k - 1) := by
      rw [← hf0ev, ← hfEarev, ← hfGev a b, hsound]
    exact hEq
  let _ : DecidableRel (Hf ⊔ edge af bf).Adj := Classical.decRel _
  exact ⟨Vf, hFint, hDec, Hf, af, bf, habf, hnadjf, hcard_Vf, hplanf,
    (degLE_iff_degree_le _ 4).2 (fun x => hdegf x), hchi_eq, hcomp, fInt, hfInt_ev⟩

/-- The lower bound on the compulsory mass used for the asymptotic statement. -/
theorem walsh_planar_deg4_family (k : ℕ) (hk : 2 ≤ k) :
    let r : ℕ := 2 ^ k
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (u v : V),
      u ≠ v ∧ ¬ H.Adj u v ∧
      Fintype.card V ≤ C_walsh * r ∧
      IsPlanar (H ⊔ edge u v) ∧
      PlanarSuperexp.DegLE (H ⊔ edge u v) 4 ∧
      fracChromaticNumber H = 3 ∧
      (∀ f : FracColoring H, f.weight = 3 →
        (1 : ℝ) / ((r : ℕ) : ℝ) ^ (r - 1) ≤ eventMass f.w {u} {v}) ∧
      ∃ fInt : IntColoring H 3 (r ^ (r - 1)), intEvent fInt.w {u} {v} = 1 := by
  obtain ⟨V,j,d,H,u,v,e,g,card,plan,deg,chi,eq,l,h⟩ := walsh_planar_deg4_exact k hk
  exact ⟨V,j,d,H,u,v,e,g,card,plan,deg,chi,fun f hf => (eq f hf).ge,l,h⟩

/-- **End-to-End Unconditional Planar Degree-`4` Superexponential Denominator Theorem
(`Theorem~\ref{planar-superexp}`)**:
for EVERY `N ≥ (4 * C_walsh) ^ 2`, there exists an `N`-vertex straight-line planar graph `H'` and
non-edge `(u', v')` such that `H' ⊔ edge u' v'` is straight-line planar of maximum degree `≤ 4`,
`χ_f(H') = 3`, `0 < χ_f(H' ⊔ edge u' v') - 3 ≤ exp(-N log N / (8 * C_walsh))`, and EVERY rational
representation `χ_f(H' ⊔ edge u' v') = p / q` (`q > 0`) satisfies
`N * log N / (8 * C_walsh) ≤ log q`! -/
theorem planar_superexp_deg4_end_to_end (N : ℕ) (hN : (4 * C_walsh) ^ 2 ≤ N) :
    ∃ (H' : SimpleGraph (Fin N)) (u' v' : Fin N),
      u' ≠ v' ∧ ¬ H'.Adj u' v' ∧
      IsPlanar (H' ⊔ edge u' v') ∧
      PlanarSuperexp.DegLE (H' ⊔ edge u' v') 4 ∧
      fracChromaticNumber H' = 3 ∧
      0 < fracChromaticNumber (H' ⊔ edge u' v') - 3 ∧
      fracChromaticNumber (H' ⊔ edge u' v') - 3 ≤ Real.exp (-((N : ℝ) * Real.log N / (8 * C_walsh))) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (H' ⊔ edge u' v') = p / q →
        (N : ℝ) * Real.log N / (8 * C_walsh) ≤ Real.log q := by
  have hC1 : 1 ≤ C_walsh := by unfold C_walsh; norm_num
  have hdiv4 : 4 ≤ N / C_walsh := by
    have h4 : 4 * C_walsh ≤ N := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).2 h4
  let k : ℕ := Nat.log 2 (N / C_walsh)
  have hk2 : 2 ≤ k := by
    have h4 : 2 ^ 2 ≤ N / C_walsh := by simpa using hdiv4
    exact Nat.le_log_of_pow_le (by decide) h4
  have hpow_le : 2 ^ k ≤ N / C_walsh := Nat.pow_log_le_self 2 (by omega)
  have hpow_gt : N / C_walsh < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (N / C_walsh)
  have hCr_le : C_walsh * 2 ^ k ≤ N := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hpow_le
  have hN_lt : N < 2 * C_walsh * 2 ^ k := by
    have h1 : N < C_walsh * 2 ^ (k + 1) := by
      have := Nat.div_add_mod N C_walsh
      have hmod : N % C_walsh < C_walsh := Nat.mod_lt N (by omega)
      nlinarith
    rw [pow_succ] at h1; linarith
  obtain ⟨V, _, _, H, u, v, huv, hnadj, hcard, hplan, hdeg, hchi, hcomp, fInt, hfInt_ev⟩ :=
    walsh_planar_deg4_family k hk2
  exact planar_superexp_asymptotic hC1 hN hN_lt (hcard.trans hCr_le) H u v huv hnadj hplan hdeg hchi hcomp fInt hfInt_ev

end PlanarSuperexpEndToEnd

end FracDenom

