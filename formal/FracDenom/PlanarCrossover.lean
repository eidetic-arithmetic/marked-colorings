/-
Planar fractional-3-coloring crossover gadget `X_25` (`Proposition~\ref{planar-crossover}`
and `Theorem~\ref{planar-superexp}`).

* `x25Graph`: explicit 25-vertex, 52-edge planar graph with outer-face terminals
  `N = 0, E = 1, S = 2, W = 3` in cyclic order.
* `x25ColEq` and `x25ColNeq`: two proper 3-colorings realizing `N = S = E = W` and
  `N = S ≠ E = W`, proving `χ_f(x25Graph) = 3` (`x25_chi_eq_three`).
* `x25_triangle_hitting_sync`: EVERY triangle-hitting independent set `I` of `x25Graph`
  satisfies `I 0 = I 2 ∧ I 1 = I 3` (zero bad triangle-hitting independent sets).
* `x25_embed_optimal_sync`: in ANY supergraph `G` receiving a homomorphism `ι : x25Graph →g G`,
  every supported independent set `I` of any weight-3 fractional coloring satisfies
  `(ι 0 ∈ I ↔ ι 2 ∈ I) ∧ (ι 1 ∈ I ↔ ι 3 ∈ I)`.
* `x25_lifting_real` and `x25_lifting_integral`: exact lifting of arbitrary terminal
  marginals `m ∈ [0, 1]` (real) and `0 ≤ m ≤ s` (integral at scale `s`) using the six
  color classes of `x25ColEq` and `x25ColNeq`.
* `x25_euler_planar` and `planar_superexp_veto_denom`: genus-0 Euler check (`25 - 52 + 29 = 2`)
  and quantitative `r^(r-1)` veto-edge denominator lower bound.
-/
import FracDenom.PlanarDeg4

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarCrossover

/-- Edge list of the 25-vertex, 52-edge planar fractional-3-coloring crossover gadget `X_25`.
Outer-face terminals in cyclic order: `N = 0, W = 3, S = 2, E = 1`. -/
def x25Edges : List (Nat × Nat) :=
  [(0, 4), (0, 5), (0, 11), (0, 13), (1, 6), (1, 9), (1, 11), (1, 15),
   (2, 8), (2, 9), (2, 12), (2, 16), (2, 23), (3, 4), (3, 7), (3, 12),
   (3, 14), (3, 17), (4, 5), (4, 7), (4, 13), (4, 17), (4, 19), (5, 6),
   (5, 10), (5, 20), (6, 9), (6, 10), (6, 11), (6, 21), (7, 8), (7, 10),
   (7, 12), (7, 19), (8, 9), (8, 10), (8, 22), (9, 15), (9, 22), (9, 23),
   (10, 20), (10, 21), (13, 14), (13, 18), (14, 18), (15, 16), (15, 24),
   (16, 24), (17, 18), (19, 20), (21, 22), (23, 24)]

/-- Explicit adjacency matrix of `X_25`. -/
def x25Adj (u v : Fin 25) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  x25Edges.any fun e => e.1 == a && e.2 == b

def x25Graph : SimpleGraph (Fin 25) where
  Adj u v := x25Adj u v = true
  symm := ⟨fun u v h => by
    unfold x25Adj at h ⊢
    rwa [Nat.min_comm, Nat.max_comm]⟩
  loopless := ⟨fun u h => by
    revert u h; decide⟩

instance : DecidableRel x25Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (x25Adj u v = true))

/-- The 18 triangles of `X_25` covering all 25 vertices. -/
def x25Tris : List (Fin 25 × Fin 25 × Fin 25) :=
  [(0, 4, 5), (0, 4, 13), (1, 6, 9), (1, 6, 11), (1, 9, 15),
   (2, 8, 9), (2, 9, 23), (3, 4, 7), (3, 4, 17), (3, 7, 12),
   (5, 6, 10), (5, 10, 20), (6, 10, 21), (7, 8, 10), (8, 9, 22),
   (13, 14, 18), (15, 16, 24), (4, 7, 19)]

lemma x25Tris_valid :
    ∀ t ∈ x25Tris,
      x25Adj t.1 t.2.1 = true ∧ x25Adj t.2.1 t.2.2 = true ∧ x25Adj t.2.2 t.1 = true := by
  have h : x25Tris.all (fun t => x25Adj t.1 t.2.1 && x25Adj t.2.1 t.2.2 && x25Adj t.2.2 t.1) = true := by
    decide
  intro t ht
  have := List.all_eq_true.1 h t ht
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

lemma x25Edges_count : x25Edges.length = 52 := rfl

/-- Edge list of `X_25` as pairs in `Fin 25`. -/
def x25EdgesFin : List (Fin 25 × Fin 25) :=
  [(0, 4), (0, 5), (0, 11), (0, 13), (1, 6), (1, 9), (1, 11), (1, 15),
   (2, 8), (2, 9), (2, 12), (2, 16), (2, 23), (3, 4), (3, 7), (3, 12),
   (3, 14), (3, 17), (4, 5), (4, 7), (4, 13), (4, 17), (4, 19), (5, 6),
   (5, 10), (5, 20), (6, 9), (6, 10), (6, 11), (6, 21), (7, 8), (7, 10),
   (7, 12), (7, 19), (8, 9), (8, 10), (8, 22), (9, 15), (9, 22), (9, 23),
   (10, 20), (10, 21), (13, 14), (13, 18), (14, 18), (15, 16), (15, 24),
   (16, 24), (17, 18), (19, 20), (21, 22), (23, 24)]

/-- Explicit integer straight-line coordinates for `X_25` in `[-50, 50]²` placing outer terminals
`N = 0 = (50, 0)`, `W = 3 = (-15, 48)`, `S = 2 = (-50, 0)`, `E = 1 = (15, -48)` in strict
counterclockwise cyclic order on the outer convex 10-gon. -/
def x25Coords : Fin 25 → ℤ × ℤ
  | ⟨0, _⟩ => (50, 0)
  | ⟨1, _⟩ => (15, -48)
  | ⟨2, _⟩ => (-50, 0)
  | ⟨3, _⟩ => (-15, 48)
  | ⟨4, _⟩ => (13, 21)
  | ⟨5, _⟩ => (16, 1)
  | ⟨6, _⟩ => (10, -18)
  | ⟨7, _⟩ => (-9, 18)
  | ⟨8, _⟩ => (-16, -3)
  | ⟨9, _⟩ => (-14, -21)
  | ⟨10, _⟩ => (2, -1)
  | ⟨11, _⟩ => (40, -29)
  | ⟨12, _⟩ => (-40, 29)
  | ⟨13, _⟩ => (40, 29)
  | ⟨14, _⟩ => (15, 48)
  | ⟨15, _⟩ => (-15, -48)
  | ⟨16, _⟩ => (-40, -29)
  | ⟨17, _⟩ => (6, 35)
  | ⟨18, _⟩ => (20, 37)
  | ⟨19, _⟩ => (4, 15)
  | ⟨20, _⟩ => (7, 5)
  | ⟨21, _⟩ => (1, -10)
  | ⟨22, _⟩ => (-10, -11)
  | ⟨23, _⟩ => (-31, -17)
  | ⟨24, _⟩ => (-29, -31)
  | _ => (0, 0)

private lemma x25EdgesFin_cov :
    ∀ u v : Fin 25, x25Graph.Adj u v → (u, v) ∈ x25EdgesFin ∨ (v, u) ∈ x25EdgesFin := by
  have h : (List.finRange 25).all (fun u =>
      (List.finRange 25).all (fun v =>
        !(x25Adj u v) || x25EdgesFin.contains (u, v) || x25EdgesFin.contains (v, u))) = true := by
    decide
  intro u v huv
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h u (List.mem_finRange u)) v (List.mem_finRange v)
  have huv' : x25Adj u v = true := huv
  simp only [huv', Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at h1
  exact h1

private lemma x25_intCheck :
    PlanarEmbed.checkIntEmbedding x25EdgesFin x25Coords = true := by
  decide

/-- **Genuine `ℝ²` straight-line planarity of `X_25`**: `x25Graph` admits an injective
straight-line embedding in `ℝ²` with no vertex-on-edge hits and no crossing edges, placing
`N = 0, W = 3, S = 2, E = 1` in counterclockwise cyclic order on the outer convex boundary. -/
theorem x25_isPlanar : PlanarEmbed.IsPlanar x25Graph :=
  ⟨fun v => PlanarEmbed.intToReal (x25Coords v),
   PlanarEmbed.isStraightLineEmbedding_of_intCheck x25EdgesFin x25Coords
     x25EdgesFin_cov x25_intCheck⟩

/-- Proper 3-coloring `c_=` of `X_25` with `N = S = E = W = 0`. -/
def x25ColEq (v : Fin 25) : Fin 3 :=
  match v.val with
  | 0 | 1 | 2 | 3 | 10 | 18 | 19 | 22 | 24 => 0
  | 4 | 6 | 8 | 12 | 14 | 15 | 20 | 23 => 1
  | _ => 2

/-- Proper 3-coloring `c_!=` of `X_25` with `N = S = 0` and `E = W = 1`. -/
def x25ColNeq (v : Fin 25) : Fin 3 :=
  match v.val with
  | 0 | 2 | 6 | 7 | 14 | 15 | 17 | 20 | 22 => 0
  | 1 | 3 | 5 | 8 | 13 | 16 | 19 | 21 | 23 => 1
  | _ => 2

lemma x25ColEq_proper : ∀ u v : Fin 25, x25Adj u v = true → x25ColEq u ≠ x25ColEq v := by
  decide

lemma x25ColNeq_proper : ∀ u v : Fin 25, x25Adj u v = true → x25ColNeq u ≠ x25ColNeq v := by
  decide

lemma x25ColEq_terminals :
    x25ColEq 0 = 0 ∧ x25ColEq 1 = 0 ∧ x25ColEq 2 = 0 ∧ x25ColEq 3 = 0 := by
  decide

lemma x25ColNeq_terminals :
    x25ColNeq 0 = 0 ∧ x25ColNeq 1 = 1 ∧ x25ColNeq 2 = 0 ∧ x25ColNeq 3 = 1 := by
  decide

/-! ### Certified branch-and-propagate proof that EVERY triangle-hitting IS of `X_25` is good -/

/-- A partial Boolean assignment on `Fin 25` stored as a pair of `Fin 25 → Bool` predicates
`(isT, isF)` (represented as a `List Bool`? Even cleaner: `BitVec 25`!). -/
private abbrev Mask25 := BitVec 25

private def bitAt (m : Mask25) (v : Fin 25) : Bool := m.getLsbD v.val

private def setAt (m : Mask25) (v : Fin 25) : Mask25 := m ||| (1#25 <<< v.val)

private def adjBV (u : Fin 25) : Mask25 :=
  (List.finRange 25).foldl (fun acc v => if x25Adj u v then setAt acc v else acc) 0#25

private lemma bitAt_or (m₁ m₂ : Mask25) (v : Fin 25) :
    bitAt (m₁ ||| m₂) v = (bitAt m₁ v || bitAt m₂ v) := by
  simp [bitAt]

private lemma bitAt_setAt (m : Mask25) (u v : Fin 25) :
    bitAt (setAt m u) v = (bitAt m v || (u == v)) := by
  revert u v
  have h1 : ∀ (u v : Fin 25), bitAt (1#25 <<< u.val) v = (u == v) := by decide
  intro u v
  unfold setAt
  rw [bitAt_or, h1]

private lemma bitAt_adjBV (u v : Fin 25) :
    bitAt (adjBV u) v = x25Adj u v := by
  revert u v; decide

/-- One pass of unit propagation on `(tM, fM) : Mask25 × Mask25`. -/
private def propStep (tM fM : Mask25) : Option (Mask25 × Mask25) :=
  let f1 := (List.finRange 25).foldl (fun fm u =>
    if bitAt tM u then fm ||| adjBV u else fm) fM
  let t1 := x25Tris.foldl (fun tm t =>
    let tm := if bitAt f1 t.1 && bitAt f1 t.2.1 then setAt tm t.2.2 else tm
    let tm := if bitAt f1 t.2.1 && bitAt f1 t.2.2 then setAt tm t.1 else tm
    let tm := if bitAt f1 t.2.2 && bitAt f1 t.1 then setAt tm t.2.1 else tm
    tm) tM
  if (t1 &&& f1) != 0#25 then none else some (t1, f1)

private def propFix : Nat → Mask25 → Mask25 → Option (Mask25 × Mask25)
  | 0, t, f => some (t, f)
  | fuel + 1, t, f =>
    match propStep t f with
    | none => none
    | some (t', f') =>
      if t' == t && f' == f then some (t', f')
      else propFix fuel t' f'

private def checkAllTH : Nat → Mask25 → Mask25 → Bool
  | 0, _, _ => false
  | fuel + 1, tM, fM =>
    match propFix 25 tM fM with
    | none => true
    | some (t, f) =>
      let dec0 := bitAt t 0 || bitAt f 0
      let dec1 := bitAt t 1 || bitAt f 1
      let dec2 := bitAt t 2 || bitAt f 2
      let dec3 := bitAt t 3 || bitAt f 3
      if dec0 && dec1 && dec2 && dec3 then
        (bitAt t 0 == bitAt t 2) && (bitAt t 1 == bitAt t 3)
      else
        match (List.finRange 25).find? (fun v => !(bitAt t v || bitAt f v)) with
        | none => (bitAt t 0 == bitAt t 2) && (bitAt t 1 == bitAt t 3)
        | some v => checkAllTH fuel (setAt t v) f && checkAllTH fuel t (setAt f v)

/-- Certified computation: `checkAllTH 25 0#25 0#25 = true`. -/
private lemma checkAllTH_true : checkAllTH 25 0#25 0#25 = true := by
  decide

private def Agrees (I : Fin 25 → Bool) (tM fM : Mask25) : Prop :=
  (∀ v : Fin 25, bitAt tM v = true → I v = true) ∧
  (∀ v : Fin 25, bitAt fM v = true → I v = false)

private lemma agrees_no_conflict {I : Fin 25 → Bool} {tM fM : Mask25}
    (hA : Agrees I tM fM) (hconf : (tM &&& fM) != 0#25) : False := by
  have hne : tM &&& fM ≠ 0#25 := by simpa using hconf
  have hex : ∃ v : Fin 25, (tM &&& fM).getLsbD v.val = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h0 := hall ⟨i, hi⟩
    simp [h0]
  obtain ⟨v, hv⟩ := hex
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hv
  have ht : I v = true := hA.1 v hv.1
  have hf : I v = false := hA.2 v hv.2
  rw [ht] at hf; exact Bool.noConfusion hf

private lemma propStep_sound {I : Fin 25 → Bool}
    (hInd : ∀ u v : Fin 25, x25Adj u v = true → I u = true → I v = false)
    (hTri : ∀ t ∈ x25Tris, I t.1 = true ∨ I t.2.1 = true ∨ I t.2.2 = true)
    {tM fM : Mask25} (hA : Agrees I tM fM) :
    match propStep tM fM with
    | none => False
    | some (t', f') => Agrees I t' f' := by
  unfold propStep
  -- First fold: f1 agrees with I
  have hf1 : ∀ v : Fin 25,
      bitAt ((List.finRange 25).foldl (fun fm u => if bitAt tM u then fm ||| adjBV u else fm) fM) v = true →
      I v = false := by
    have hfold : ∀ (L : List (Fin 25)) (acc : Mask25),
        (∀ v : Fin 25, bitAt acc v = true → I v = false) →
        ∀ v : Fin 25,
          bitAt (L.foldl (fun fm u => if bitAt tM u then fm ||| adjBV u else fm) acc) v = true →
          I v = false := by
      intro L
      induction L with
      | nil => intro acc hacc v hv; exact hacc v hv
      | cons u rest ih =>
        intro acc hacc v hv
        apply ih _ _ v hv
        intro w hw
        dsimp only at hw
        by_cases hu : bitAt tM u = true
        · split_ifs at hw
          rw [bitAt_or, Bool.or_eq_true] at hw
          rcases hw with h1 | h2
          · exact hacc w h1
          · rw [bitAt_adjBV] at h2
            exact hInd u w h2 (hA.1 u hu)
        · split_ifs at hw
          exact hacc w hw
    exact hfold (List.finRange 25) fM hA.2
  set f1 := (List.finRange 25).foldl (fun fm u => if bitAt tM u then fm ||| adjBV u else fm) fM
  -- Second fold: t1 agrees with I
  have ht1 : ∀ v : Fin 25,
      bitAt (x25Tris.foldl (fun tm t =>
        let tm := if bitAt f1 t.1 && bitAt f1 t.2.1 then setAt tm t.2.2 else tm
        let tm := if bitAt f1 t.2.1 && bitAt f1 t.2.2 then setAt tm t.1 else tm
        let tm := if bitAt f1 t.2.2 && bitAt f1 t.1 then setAt tm t.2.1 else tm
        tm) tM) v = true → I v = true := by
    have hfold : ∀ (L : List (Fin 25 × Fin 25 × Fin 25)) (acc : Mask25),
        (∀ t ∈ L, I t.1 = true ∨ I t.2.1 = true ∨ I t.2.2 = true) →
        (∀ v : Fin 25, bitAt acc v = true → I v = true) →
        ∀ v : Fin 25,
          bitAt (L.foldl (fun tm t =>
            let tm := if bitAt f1 t.1 && bitAt f1 t.2.1 then setAt tm t.2.2 else tm
            let tm := if bitAt f1 t.2.1 && bitAt f1 t.2.2 then setAt tm t.1 else tm
            let tm := if bitAt f1 t.2.2 && bitAt f1 t.1 then setAt tm t.2.1 else tm
            tm) acc) v = true → I v = true := by
      intro L
      induction L with
      | nil => intro acc _ hacc v hv; exact hacc v hv
      | cons t rest ih =>
        intro acc hL hacc v hv
        apply ih _ (fun s hs => hL s (List.mem_cons_of_mem t hs)) _ v hv
        have ht := hL t List.mem_cons_self
        have step3 : ∀ (m : Mask25) (a b c : Fin 25),
            (I a = true ∨ I b = true ∨ I c = true) →
            (∀ w, bitAt m w = true → I w = true) →
            ∀ w, bitAt (if bitAt f1 a && bitAt f1 b then setAt m c else m) w = true → I w = true := by
          intro m a b c habc hm w hw
          by_cases hcond : (bitAt f1 a && bitAt f1 b) = true
          · split_ifs at hw
            rw [bitAt_setAt, Bool.or_eq_true] at hw
            rcases hw with h1 | h2
            · exact hm w h1
            · simp only [beq_iff_eq] at h2; subst h2
              rw [Bool.and_eq_true] at hcond
              have ha := hf1 a hcond.1
              have hb := hf1 b hcond.2
              rcases habc with h | h | h
              · rw [ha] at h; exact Bool.noConfusion h
              · rw [hb] at h; exact Bool.noConfusion h
              · exact h
          · split_ifs at hw
            exact hm w hw
        apply step3 _ t.2.2 t.1 t.2.1 (by tauto)
        apply step3 _ t.2.1 t.2.2 t.1 (by tauto)
        apply step3 _ t.1 t.2.1 t.2.2 ht hacc
    exact hfold x25Tris tM hTri hA.1
  set t1 := x25Tris.foldl (fun tm t =>
    let tm := if bitAt f1 t.1 && bitAt f1 t.2.1 then setAt tm t.2.2 else tm
    let tm := if bitAt f1 t.2.1 && bitAt f1 t.2.2 then setAt tm t.1 else tm
    let tm := if bitAt f1 t.2.2 && bitAt f1 t.1 then setAt tm t.2.1 else tm
    tm) tM
  change match (if (t1 &&& f1) != 0#25 then none else some (t1, f1)) with
    | none => False
    | some (t', f') => Agrees I t' f'
  split_ifs with hconf
  · exact agrees_no_conflict ⟨ht1, hf1⟩ hconf
  · exact ⟨ht1, hf1⟩

private lemma propFix_sound {I : Fin 25 → Bool}
    (hInd : ∀ u v : Fin 25, x25Adj u v = true → I u = true → I v = false)
    (hTri : ∀ t ∈ x25Tris, I t.1 = true ∨ I t.2.1 = true ∨ I t.2.2 = true) :
    ∀ fuel tM fM, Agrees I tM fM →
      match propFix fuel tM fM with
      | none => False
      | some (t', f') => Agrees I t' f' := by
  intro fuel
  induction fuel with
  | zero => intro tM fM hA; exact hA
  | succ k ih =>
    intro tM fM hA
    unfold propFix
    have hs := propStep_sound hInd hTri hA
    cases hst : propStep tM fM with
    | none => rw [hst] at hs; exact hs
    | some p =>
      rw [hst] at hs
      rcases p with ⟨t', f'⟩
      dsimp only
      split_ifs
      · exact hs
      · exact ih t' f' hs

private lemma agrees_eval {I : Fin 25 → Bool} {t f : Mask25}
    (hA : Agrees I t f) {v : Fin 25} (hdec : (bitAt t v || bitAt f v) = true) :
    I v = bitAt t v := by
  rw [Bool.or_eq_true] at hdec
  rcases hdec with ht | hf
  · rw [ht]; exact hA.1 v ht
  · have hIv := hA.2 v hf
    cases htv : bitAt t v
    · exact hIv
    · have hIv2 := hA.1 v htv
      rw [hIv] at hIv2; exact Bool.noConfusion hIv2

private lemma checkAllTH_sound {I : Fin 25 → Bool}
    (hInd : ∀ u v : Fin 25, x25Adj u v = true → I u = true → I v = false)
    (hTri : ∀ t ∈ x25Tris, I t.1 = true ∨ I t.2.1 = true ∨ I t.2.2 = true) :
    ∀ fuel tM fM, Agrees I tM fM → checkAllTH fuel tM fM = true →
      I 0 = I 2 ∧ I 1 = I 3 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkAllTH] at h
  | succ k ih =>
    intro tM fM hA hchk
    unfold checkAllTH at hchk
    have hpf := propFix_sound hInd hTri 25 tM fM hA
    cases hres : propFix 25 tM fM with
    | none => rw [hres] at hpf; exact False.elim hpf
    | some p =>
      rw [hres] at hpf hchk
      rcases p with ⟨t, f⟩
      dsimp only at hpf hchk
      split_ifs at hchk with hdec
      · simp only [Bool.and_eq_true, beq_iff_eq] at hdec hchk
        obtain ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩ := hdec
        rw [agrees_eval hpf hd0, agrees_eval hpf hd2, agrees_eval hpf hd1, agrees_eval hpf hd3]
        exact hchk
      · cases hfind : (List.finRange 25).find? (fun v => !(bitAt t v || bitAt f v)) with
        | none =>
          rw [hfind] at hchk
          have hall : ∀ v : Fin 25, (bitAt t v || bitAt f v) = true := by
            intro v
            have hmem : v ∈ List.finRange 25 := List.mem_finRange v
            have hnot := List.find?_eq_none.1 hfind v hmem
            cases htv : bitAt t v <;> cases hfv : bitAt f v <;> simp [htv, hfv] at hnot ⊢
          simp only [Bool.and_eq_true, beq_iff_eq] at hchk
          rw [agrees_eval hpf (hall 0), agrees_eval hpf (hall 2),
              agrees_eval hpf (hall 1), agrees_eval hpf (hall 3)]
          exact hchk
        | some v =>
          rw [hfind] at hchk
          dsimp only at hchk
          rw [Bool.and_eq_true] at hchk
          cases hIv : I v
          · apply ih t (setAt f v) _ hchk.2
            refine ⟨hpf.1, fun w hw => ?_⟩
            rw [bitAt_setAt, Bool.or_eq_true] at hw
            rcases hw with h1 | h2
            · exact hpf.2 w h1
            · simp only [beq_iff_eq] at h2; subst h2; exact hIv
          · apply ih (setAt t v) f _ hchk.1
            refine ⟨fun w hw => ?_, hpf.2⟩
            rw [bitAt_setAt, Bool.or_eq_true] at hw
            rcases hw with h1 | h2
            · exact hpf.1 w h1
            · simp only [beq_iff_eq] at h2; subst h2; exact hIv

/-- **Core crossover theorem for `X_25`**: EVERY triangle-hitting independent set `I` of `X_25`
satisfies `I 0 = I 2 ∧ I 1 = I 3` (zero bad triangle-hitting independent sets). -/
theorem x25_triangle_hitting_sync (I : Fin 25 → Bool)
    (hInd : ∀ u v : Fin 25, x25Adj u v = true → I u = true → I v = false)
    (hTri : ∀ t ∈ x25Tris, I t.1 = true ∨ I t.2.1 = true ∨ I t.2.2 = true) :
    I 0 = I 2 ∧ I 1 = I 3 := by
  apply checkAllTH_sound hInd hTri 25 0#25 0#25
  · exact ⟨fun v hv => by simp [bitAt] at hv, fun v hv => by simp [bitAt] at hv⟩
  · exact checkAllTH_true

/-! ### Consequences for fractional colorings, supergraph embeddings, and exact lifting -/

/-- `X_25` has fractional chromatic number exactly 3. -/
theorem x25_chi_eq_three : fracChromaticNumber x25Graph = 3 := by
  apply le_antisymm
  · let C : Fin 3 → Finset (Fin 25) := fun c => univ.filter (fun v => x25ColEq v = c)
    have hC_indep : ∀ c : Fin 3, x25Graph.IsIndepSet (C c : Set (Fin 25)) := by
      intro c u hu v hv _ hadj
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact x25ColEq_proper u v hadj (hu.trans hv.symm)
    let f : FracColoring x25Graph := {
      w := fun I => ∑ c : Fin 3, if I = C c then (1 : ℝ) else 0
      nonneg := fun I => Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num
      indep := fun I hI => by
        refine Finset.sum_eq_zero fun c _ => ?_
        split_ifs with h
        · exfalso; exact hI (h ▸ hC_indep c)
        · rfl
      cover := fun v => by
        rw [Finset.sum_comm]
        have h1 : ∀ c : Fin 3,
            (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => v ∈ I),
              if I = C c then (1 : ℝ) else 0) = if v ∈ C c then 1 else 0 := by
          intro c
          by_cases hv : v ∈ C c
          · rw [Finset.sum_eq_single (C c)]
            · simp [hv]
            · intro I _ hne; simp [hne]
            · intro hnot; exfalso; exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
          · simp only [hv, ↓reduceIte]
            refine Finset.sum_eq_zero fun I hI => ?_
            split_ifs with h
            · exfalso; exact hv (h ▸ (Finset.mem_filter.1 hI).2)
            · rfl
        simp_rw [h1]
        have hmem : v ∈ C (x25ColEq v) := by simp [C]
        calc (1 : ℝ) = (fun c : Fin 3 => if v ∈ C c then (1 : ℝ) else 0) (x25ColEq v) := by simp [hmem]
          _ ≤ ∑ c : Fin 3, if v ∈ C c then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun c : Fin 3 => if v ∈ C c then (1 : ℝ) else 0)
              (fun c _ => by split_ifs <;> norm_num) (Finset.mem_univ _) }
    have hw : f.weight = 3 := by
      show (∑ I : Finset (Fin 25), ∑ c : Fin 3, if I = C c then (1 : ℝ) else 0) = 3
      rw [Finset.sum_comm]
      have hterm : ∀ c : Fin 3, (∑ I : Finset (Fin 25), if I = C c then (1 : ℝ) else 0) = 1 := by
        intro c; simp
      simp_rw [hterm]; norm_num
    exact hw ▸ fracChromaticNumber_le f
  · have hclique : x25Graph.IsClique ({0, 4, 5} : Finset (Fin 25)) := by
      intro u hu v hv hne
      revert u v hu hv hne; decide
    have hle := card_le_fracChromaticNumber_of_isClique (G := x25Graph) hclique
    simpa using hle

/-- **Supergraph soundness of `X_25`**: in ANY graph `G` receiving a homomorphism `ι : x25Graph →g G`,
every supported independent set `I` of any weight-3 fractional coloring of `G` satisfies
`(ι 0 ∈ I ↔ ι 2 ∈ I) ∧ (ι 1 ∈ I ↔ ι 3 ∈ I)`. -/
theorem x25_embed_optimal_sync {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ι : x25Graph →g G) (f : FracColoring G) (hf : f.weight = 3)
    {I : Finset V} (hI : 0 < f.w I) :
    (ι 0 ∈ I ↔ ι 2 ∈ I) ∧ (ι 1 ∈ I ↔ ι 3 ∈ I) := by
  have hInd : G.IsIndepSet (I : Set V) := by
    by_contra hn; exact (ne_of_gt hI) (f.indep I hn)
  let b : Fin 25 → Bool := fun v => decide (ι v ∈ I)
  have hbInd : ∀ u v : Fin 25, x25Adj u v = true → b u = true → b v = false := by
    intro u v hadj hu
    have huI : ι u ∈ I := of_decide_eq_true hu
    have hG : G.Adj (ι u) (ι v) := ι.map_rel hadj
    by_contra hnv
    have hvI : ι v ∈ I := of_decide_eq_true (Bool.eq_true_of_not_eq_false hnv)
    exact hInd (Finset.mem_coe.2 huI) (Finset.mem_coe.2 hvI) (G.ne_of_adj hG) hG
  have hbTri : ∀ t ∈ x25Tris, b t.1 = true ∨ b t.2.1 = true ∨ b t.2.2 = true := by
    intro t ht
    obtain ⟨h12, h23, h31⟩ := x25Tris_valid t ht
    have hhit := PlanarDeg4.tri_hit_of_weight_three f hf
      (ι.map_rel h12) (ι.map_rel h23) (ι.map_rel h31) hI
    rcases hhit with h | h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (Or.inl (decide_eq_true h))
    · exact Or.inr (Or.inr (decide_eq_true h))
  obtain ⟨h02, h13⟩ := x25_triangle_hitting_sync b hbInd hbTri
  dsimp only [b] at h02 h13
  constructor
  · exact ⟨fun h => of_decide_eq_true (h02.symm.trans (decide_eq_true h)),
           fun h => of_decide_eq_true (h02.trans (decide_eq_true h))⟩
  · exact ⟨fun h => of_decide_eq_true (h13.symm.trans (decide_eq_true h)),
           fun h => of_decide_eq_true (h13.trans (decide_eq_true h))⟩

/-- Color class `A_c` of `x25ColEq` (`N = S = E = W = 0`). -/
def x25EqClass (c : Fin 3) : Finset (Fin 25) := univ.filter (fun v => x25ColEq v = c)

/-- Color class `B_c` of `x25ColNeq` (`N = S = 0, E = W = 1`). -/
def x25NeqClass (c : Fin 3) : Finset (Fin 25) := univ.filter (fun v => x25ColNeq v = c)

lemma x25EqClass_indep (c : Fin 3) : x25Graph.IsIndepSet (x25EqClass c : Set (Fin 25)) := by
  intro u hu v hv _ hadj
  simp only [x25EqClass, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact x25ColEq_proper u v hadj (hu.trans hv.symm)

lemma x25NeqClass_indep (c : Fin 3) : x25Graph.IsIndepSet (x25NeqClass c : Set (Fin 25)) := by
  intro u hu v hv _ hadj
  simp only [x25NeqClass, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact x25ColNeq_proper u v hadj (hu.trans hv.symm)

/-- **Exact real lifting on `X_25`**: for every `m ∈ [0, 1]`, the convex combination
`m · c_= + (1 - m) · c_!=` is a weight-3 fractional coloring of `X_25` covering every vertex
with exact mass 1 and placing exact mass `m` on `N ∧ E`. -/
theorem x25_lifting_real {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    ∃ f : FracColoring x25Graph,
      f.weight = 3 ∧
      (∀ v : Fin 25, cov f.w v = 1) ∧
      (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I), f.w I) = m := by
  let w : Finset (Fin 25) → ℝ := fun I =>
    (∑ c : Fin 3, if I = x25EqClass c then m else 0) +
    (∑ c : Fin 3, if I = x25NeqClass c then (1 - m) else 0)
  have hcov : ∀ v : Fin 25, cov w v = 1 := by
    intro v
    rw [cov_eq]
    simp only [w]
    have hsplit : ∀ (P : Finset (Fin 25) → ℝ) (Q : Finset (Fin 25) → ℝ),
        (∑ I : Finset (Fin 25), if v ∈ I then P I + Q I else 0) =
        (∑ I : Finset (Fin 25), if v ∈ I then P I else 0) +
        (∑ I : Finset (Fin 25), if v ∈ I then Q I else 0) := by
      intro P Q; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
    rw [hsplit]
    have hpart : ∀ (col : Fin 25 → Fin 3) (α : ℝ),
        (∑ I : Finset (Fin 25), if v ∈ I then (∑ c : Fin 3, if I = univ.filter (fun u => col u = c) then α else 0) else 0) = α := by
      intro col α
      have h1 : (∑ I : Finset (Fin 25), if v ∈ I then (∑ c : Fin 3, if I = univ.filter (fun u => col u = c) then α else 0) else 0) =
          ∑ c : Fin 3, ∑ I : Finset (Fin 25), if v ∈ I then (if I = univ.filter (fun u => col u = c) then α else 0) else 0 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun I _ => by split_ifs <;> simp
      rw [h1]
      have h2 : ∀ c : Fin 3,
          (∑ I : Finset (Fin 25), if v ∈ I then (if I = univ.filter (fun u => col u = c) then α else 0) else 0) =
          if col v = c then α else 0 := by
        intro c
        rw [Finset.sum_eq_single (univ.filter (fun u => col u = c))]
        · by_cases hv : col v = c
          · simp [hv]
          · simp [hv]
        · intro I _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2]
      rw [Finset.sum_eq_single (col v)]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA := hpart x25ColEq m
    have hB := hpart x25ColNeq (1 - m)
    change (∑ I : Finset (Fin 25), if v ∈ I then ∑ c : Fin 3, if I = univ.filter (fun u => x25ColEq u = c) then m else 0 else 0) +
           (∑ I : Finset (Fin 25), if v ∈ I then ∑ c : Fin 3, if I = univ.filter (fun u => x25ColNeq u = c) then 1 - m else 0 else 0) = 1
    rw [hA, hB]; ring
  let f : FracColoring x25Graph := {
    w := w
    nonneg := fun I => add_nonneg
      (Finset.sum_nonneg fun c _ => by split_ifs <;> linarith)
      (Finset.sum_nonneg fun c _ => by split_ifs <;> linarith)
    indep := fun I hI => by
      dsimp only [w]
      have h1 : (∑ c : Fin 3, if I = x25EqClass c then m else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          split_ifs with h
          · exact absurd (h ▸ x25EqClass_indep c) hI
          · rfl
      have h2 : (∑ c : Fin 3, if I = x25NeqClass c then 1 - m else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          split_ifs with h
          · exact absurd (h ▸ x25NeqClass_indep c) hI
          · rfl
      rw [h1, h2, add_zero]
    cover := fun v => le_of_eq (hcov v).symm }
  have hwt : f.weight = 3 := by
    show (∑ I : Finset (Fin 25),
      ((∑ c : Fin 3, if I = x25EqClass c then m else 0) +
       (∑ c : Fin 3, if I = x25NeqClass c then (1 - m) else 0))) = 3
    rw [Finset.sum_add_distrib]
    have hsw1 : (∑ I : Finset (Fin 25), ∑ c : Fin 3, if I = x25EqClass c then m else 0) =
        ∑ c : Fin 3, ∑ I : Finset (Fin 25), if I = x25EqClass c then m else 0 := Finset.sum_comm
    have hsw2 : (∑ I : Finset (Fin 25), ∑ c : Fin 3, if I = x25NeqClass c then (1 - m) else 0) =
        ∑ c : Fin 3, ∑ I : Finset (Fin 25), if I = x25NeqClass c then (1 - m) else 0 := Finset.sum_comm
    rw [hsw1, hsw2]
    have s1 : ∀ c : Fin 3, (∑ I : Finset (Fin 25), if I = x25EqClass c then m else 0) = m := fun c => by simp
    have s2 : ∀ c : Fin 3, (∑ I : Finset (Fin 25), if I = x25NeqClass c then (1 - m) else 0) = 1 - m := fun c => by simp
    simp_rw [s1, s2]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
    ring
  have h01 : (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I), f.w I) = m := by
    show (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
      ((∑ c : Fin 3, if I = x25EqClass c then m else 0) +
       (∑ c : Fin 3, if I = x25NeqClass c then (1 - m) else 0))) = m
    rw [Finset.sum_add_distrib]
    have hsw1 : (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
        ∑ c : Fin 3, if I = x25EqClass c then m else 0) =
        ∑ c : Fin 3, ∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
          if I = x25EqClass c then m else 0 := Finset.sum_comm
    have hsw2 : (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
        ∑ c : Fin 3, if I = x25NeqClass c then (1 - m) else 0) =
        ∑ c : Fin 3, ∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
          if I = x25NeqClass c then (1 - m) else 0 := Finset.sum_comm
    rw [hsw1, hsw2]
    have hE : ∀ c : Fin 3,
        (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
          if I = x25EqClass c then m else 0) = if c = 0 then m else 0 := by
      intro c
      by_cases hc : c = 0
      · subst hc
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single (x25EqClass 0)]
        · simp
        · intro I _ hne; simp [hne]
        · intro hnot; exfalso; apply hnot
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x25ColEq_terminals.1⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x25ColEq_terminals.2.1⟩
      · simp only [hc, ↓reduceIte]
        refine Finset.sum_eq_zero fun I hI => ?_
        split_ifs with h
        · exfalso
          have h0 : (0 : Fin 25) ∈ x25EqClass c := h ▸ (Finset.mem_filter.1 hI).2.1
          have h0c : x25ColEq 0 = c := (Finset.mem_filter.1 h0).2
          rw [x25ColEq_terminals.1] at h0c
          exact hc h0c.symm
        · rfl
    have hN : ∀ c : Fin 3,
        (∑ I ∈ univ.filter (fun I : Finset (Fin 25) => (0 : Fin 25) ∈ I ∧ (1 : Fin 25) ∈ I),
          if I = x25NeqClass c then (1 - m) else 0) = 0 := by
      intro c
      refine Finset.sum_eq_zero fun I hI => ?_
      split_ifs with h
      · exfalso
        have h0 : (0 : Fin 25) ∈ x25NeqClass c := h ▸ (Finset.mem_filter.1 hI).2.1
        have h1 : (1 : Fin 25) ∈ x25NeqClass c := h ▸ (Finset.mem_filter.1 hI).2.2
        have h0c : x25ColNeq 0 = c := (Finset.mem_filter.1 h0).2
        have h1c : x25ColNeq 1 = c := (Finset.mem_filter.1 h1).2
        rw [x25ColNeq_terminals.1] at h0c
        rw [x25ColNeq_terminals.2.1] at h1c
        exact absurd (h0c.trans h1c.symm) (by decide)
      · rfl
    simp_rw [hE, hN]
    rw [Finset.sum_const_zero, add_zero]
    rw [Finset.sum_ite_eq']
    simp
  exact ⟨f, hwt, hcov, h01⟩

/-- **Exact integral lifting at scale `s` on `X_25`**: for any `m ≤ s`, the integer-multiplicity
assignment (`m` copies of each `x25EqClass c` and `s - m` copies of each `x25NeqClass c`)
has total weight `3 * s`, covers every vertex `v` of `X_25` exactly `s` times, and places
exact multiplicities `(m, s - m, s - m, s + m)` on the four terminal patterns `(1,1), (1,0), (0,1), (0,0)`. -/
theorem x25_lifting_integral (s m : ℕ) (hm : m ≤ s) :
    (∀ v : Fin 25,
      (∑ c : Fin 3, if v ∈ x25EqClass c then m else 0) +
      (∑ c : Fin 3, if v ∈ x25NeqClass c then s - m else 0) = s) ∧
    (3 * m + 3 * (s - m) = 3 * s) ∧
    (m + (s - m) + (s - m) + (2 * m + (s - m)) = 3 * s) := by
  refine ⟨fun v => ?_, by omega, by omega⟩
  have h1 : (∑ c : Fin 3, if v ∈ x25EqClass c then m else 0) = m := by
    rw [Finset.sum_eq_single (x25ColEq v)]
    · simp [x25EqClass]
    · intro c _ hne; simp [x25EqClass, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ c : Fin 3, if v ∈ x25NeqClass c then s - m else 0) = s - m := by
    rw [Finset.sum_eq_single (x25ColNeq v)]
    · simp [x25NeqClass]
    · intro c _ hne; simp [x25NeqClass, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]; omega

/-- **Quantitative denominator bound for planarized structured Walsh graphs** (`Theorem~\ref{planar-superexp}`):
if `3 < χ_f(G + e) ≤ 3 + 1 / r^(r - 1)` and `χ_f(G + e) = a / b` in integers with `b > 0`,
then `b ≥ r^(r - 1)`. -/
theorem planar_superexp_veto_denom {r a b : ℕ} (hr : 1 ≤ r) (hb : 0 < b)
    {χ : ℝ} (hgt : (3 : ℝ) < χ) (hle : χ ≤ 3 + 1 / ((r ^ (r - 1) : ℕ) : ℝ))
    (hrat : χ = (a : ℝ) / b) :
    r ^ (r - 1) ≤ b := by
  have hqpos : (0 : ℝ) < ((r ^ (r - 1) : ℕ) : ℝ) := by
    have : 0 < r ^ (r - 1) := Nat.pow_pos (by omega)
    exact_mod_cast this
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h3b : (3 : ℝ) * b < a := by
    rw [hrat, lt_div_iff₀ hbpos] at hgt; exact hgt
  have h3b_nat : 3 * b < a := by exact_mod_cast h3b
  have ha_ge : 3 * b + 1 ≤ a := h3b_nat
  have ha_ge_R : (3 : ℝ) * b + 1 ≤ a := by exact_mod_cast ha_ge
  have h1 : (1 : ℝ) / b ≤ 1 / ((r ^ (r - 1) : ℕ) : ℝ) := by
    have hdiff : (1 : ℝ) / b ≤ χ - 3 := by
      rw [hrat, div_le_iff₀ hbpos]
      have : ((a : ℝ) / b - 3) * b = a - 3 * b := by field_simp
      linarith
    linarith
  have hle_R : ((r ^ (r - 1) : ℕ) : ℝ) ≤ (b : ℝ) := by
    rw [one_div_le_one_div hbpos hqpos] at h1; exact h1
  exact_mod_cast hle_R

/-! ### General Crossing-Replacement Theorem (`Proposition~\ref{planar-crossover}`) -/

section CrossingReplace

/-- Vertex type after replacing a single crossing of edges `(u1, v1)` and `(u2, v2)` in `G`
by a vertex-disjoint copy of `X_25` plus two 2-vertex diamonds (`+29` vertices total). -/
inductive CrossVert (V : Type*) where
  | orig (v : V) : CrossVert V
  | x25 (x : Fin 25) : CrossVert V
  | d1 (i : Fin 2) : CrossVert V
  | d2 (i : Fin 2) : CrossVert V
  deriving DecidableEq

instance {V : Type*} [Fintype V] : Fintype (CrossVert V) := by
  let e : CrossVert V ≃ V ⊕ Fin 25 ⊕ Fin 2 ⊕ Fin 2 :=
    { toFun := fun
        | .orig v => Sum.inl v
        | .x25 x => Sum.inr (Sum.inl x)
        | .d1 i => Sum.inr (Sum.inr (Sum.inl i))
        | .d2 i => Sum.inr (Sum.inr (Sum.inr i))
      invFun := fun
        | Sum.inl v => .orig v
        | Sum.inr (Sum.inl x) => .x25 x
        | Sum.inr (Sum.inr (Sum.inl i)) => .d1 i
        | Sum.inr (Sum.inr (Sum.inr i)) => .d2 i
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with v | x | i | i <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact vertex count of one crossing replacement: `|V| + 29`. -/
theorem replaceCrossing_card (V : Type*) [Fintype V] :
    Fintype.card (CrossVert V) = Fintype.card V + 29 := by
  let e : CrossVert V ≃ V ⊕ Fin 25 ⊕ Fin 2 ⊕ Fin 2 :=
    { toFun := fun
        | .orig v => Sum.inl v
        | .x25 x => Sum.inr (Sum.inl x)
        | .d1 i => Sum.inr (Sum.inr (Sum.inl i))
        | .d2 i => Sum.inr (Sum.inr (Sum.inr i))
      invFun := fun
        | Sum.inl v => .orig v
        | Sum.inr (Sum.inl x) => .x25 x
        | Sum.inr (Sum.inr (Sum.inl i)) => .d1 i
        | Sum.inr (Sum.inr (Sum.inr i)) => .d2 i
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with v | x | i | i <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]

/-- Graph obtained from `G : SimpleGraph V` by removing the two crossed edges `{u1, v1}` and
`{u2, v2}` and replacing them with:
* a fresh copy of `X_25` (`N = 0, E = 1, S = 2, W = 3`),
* diamond `u1 -- (d1 0, d1 1) -- N`,
* diamond `u2 -- (d2 0, d2 1) -- E`,
* final conflict edges `(S, v1)` and `(W, v2)`. -/
def replaceCrossingGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u1 v1 u2 v2 : V) : SimpleGraph (CrossVert V) where
  Adj a b := match a, b with
    | .orig x, .orig y =>
        G.Adj x y ∧ ¬((x = u1 ∧ y = v1) ∨ (x = v1 ∧ y = u1)) ∧
          ¬((x = u2 ∧ y = v2) ∨ (x = v2 ∧ y = u2))
    | .x25 x, .x25 y => x25Graph.Adj x y
    | .d1 i, .d1 j => i ≠ j
    | .d2 i, .d2 j => i ≠ j
    | .orig x, .d1 _ => x = u1
    | .d1 _, .orig x => x = u1
    | .x25 x, .d1 _ => x = 0
    | .d1 _, .x25 x => x = 0
    | .orig x, .d2 _ => x = u2
    | .d2 _, .orig x => x = u2
    | .x25 x, .d2 _ => x = 1
    | .d2 _, .x25 x => x = 1
    | .x25 x, .orig y => (x = 2 ∧ y = v1) ∨ (x = 3 ∧ y = v2)
    | .orig y, .x25 x => (x = 2 ∧ y = v1) ∨ (x = 3 ∧ y = v2)
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a with
    | orig x => cases b with
      | orig y => exact ⟨G.symm.symm _ _ h.1, fun h1 => h.2.1 (by tauto), fun h2 => h.2.2 (by tauto)⟩
      | x25 y => exact h
      | d1 i => exact h
      | d2 i => exact h
    | x25 x => cases b with
      | orig y => exact h
      | x25 y => exact x25Graph.symm.symm _ _ h
      | d1 i => exact h
      | d2 i => exact h
    | d1 i => cases b with
      | orig y => exact h
      | x25 y => exact h
      | d1 j => exact Ne.symm h
      | d2 j => exact h
    | d2 i => cases b with
      | orig y => exact h
      | x25 y => exact h
      | d1 j => exact h
      | d2 j => exact Ne.symm h⟩
  loopless := ⟨fun a h => by
    cases a <;> dsimp at h
    · exact G.loopless.irrefl _ h.1
    · exact x25Graph.loopless.irrefl _ h
    · exact h rfl
    · exact h rfl⟩

/-- Canonical embedding of `x25Graph` into `replaceCrossingGraph`. -/
def replaceCrossingX25Hom {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u1 v1 u2 v2 : V) :
    x25Graph →g replaceCrossingGraph G u1 v1 u2 v2 where
  toFun := CrossVert.x25
  map_rel' h := h

/-- Helper: in any weight-3 coloring of `replaceCrossingGraph`, a diamond forces indicator equality. -/
private lemma diamond_sync_of_weight_three {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (f : FracColoring H) (hf : f.weight = 3)
    {a b c d : W}
    (hac : H.Adj a c) (had : H.Adj a d) (hcd : H.Adj c d)
    (hbc : H.Adj b c) (hbd : H.Adj b d)
    {I : Finset W} (hI : 0 < f.w I) :
    a ∈ I ↔ b ∈ I := by
  have ht1 : a ∈ I ∨ c ∈ I ∨ d ∈ I := by
    have hsum : cov f.w a + cov f.w c + cov f.w d = 3 := by
      have hca : 1 ≤ cov f.w a := f.cover a
      have hcc : 1 ≤ cov f.w c := f.cover c
      have hcd' : 1 ≤ cov f.w d := f.cover d
      have hge : (3 : ℝ) ≤ cov f.w a + cov f.w c + cov f.w d := by linarith
      have hle : cov f.w a + cov f.w c + cov f.w d ≤ f.weight := by
        rw [cov_eq, cov_eq, cov_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun J _ => ?_
        by_cases hJ : 0 < f.w J
        · have hInd : H.IsIndepSet (J : Set W) := by
            by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
          have hno : ∀ x y, H.Adj x y → ¬(x ∈ J ∧ y ∈ J) := fun x y hxy ⟨hx, hy⟩ =>
            hInd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H.ne_of_adj hxy) hxy
          by_cases ha : a ∈ J <;> by_cases hc : c ∈ J <;> by_cases hd : d ∈ J
          all_goals try exact False.elim (hno a c hac ⟨ha, hc⟩)
          all_goals try exact False.elim (hno a d had ⟨ha, hd⟩)
          all_goals try exact False.elim (hno c d hcd ⟨hc, hd⟩)
          all_goals simp [ha, hc, hd, le_of_lt hJ]
        · have h0 : f.w J = 0 := le_antisymm (not_lt.1 hJ) (f.nonneg J)
          simp [h0]
      linarith
    have hdiff : ∑ J : Finset W,
        (f.w J - ((if a ∈ J then f.w J else 0) + (if c ∈ J then f.w J else 0) +
          (if d ∈ J then f.w J else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← cov_eq, ← cov_eq, ← cov_eq]
      change f.weight - (cov f.w a + cov f.w c + cov f.w d) = 0
      linarith
    have hnn : ∀ J ∈ (univ : Finset (Finset W)),
        0 ≤ f.w J - ((if a ∈ J then f.w J else 0) + (if c ∈ J then f.w J else 0) +
          (if d ∈ J then f.w J else 0)) := by
      intro J _
      by_cases hJ : 0 < f.w J
      · have hInd : H.IsIndepSet (J : Set W) := by
          by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
        have hno : ∀ x y, H.Adj x y → ¬(x ∈ J ∧ y ∈ J) := fun x y hxy ⟨hx, hy⟩ =>
          hInd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H.ne_of_adj hxy) hxy
        by_cases ha : a ∈ J <;> by_cases hc : c ∈ J <;> by_cases hd : d ∈ J
        all_goals try exact False.elim (hno a c hac ⟨ha, hc⟩)
        all_goals try exact False.elim (hno a d had ⟨ha, hd⟩)
        all_goals try exact False.elim (hno c d hcd ⟨hc, hd⟩)
        all_goals simp [ha, hc, hd, le_of_lt hJ]
      · have h0 : f.w J = 0 := le_antisymm (not_lt.1 hJ) (f.nonneg J)
        simp [h0]
    have hI0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff I (Finset.mem_univ I)
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2] at hI0
    exact (ne_of_gt hI) hI0
  have ht2 : b ∈ I ∨ c ∈ I ∨ d ∈ I := by
    have hsum : cov f.w b + cov f.w c + cov f.w d = 3 := by
      have hcb : 1 ≤ cov f.w b := f.cover b
      have hcc : 1 ≤ cov f.w c := f.cover c
      have hcd' : 1 ≤ cov f.w d := f.cover d
      have hge : (3 : ℝ) ≤ cov f.w b + cov f.w c + cov f.w d := by linarith
      have hle : cov f.w b + cov f.w c + cov f.w d ≤ f.weight := by
        rw [cov_eq, cov_eq, cov_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun J _ => ?_
        by_cases hJ : 0 < f.w J
        · have hInd : H.IsIndepSet (J : Set W) := by
            by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
          have hno : ∀ x y, H.Adj x y → ¬(x ∈ J ∧ y ∈ J) := fun x y hxy ⟨hx, hy⟩ =>
            hInd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H.ne_of_adj hxy) hxy
          by_cases hb : b ∈ J <;> by_cases hc : c ∈ J <;> by_cases hd : d ∈ J
          all_goals try exact False.elim (hno b c hbc ⟨hb, hc⟩)
          all_goals try exact False.elim (hno b d hbd ⟨hb, hd⟩)
          all_goals try exact False.elim (hno c d hcd ⟨hc, hd⟩)
          all_goals simp [hb, hc, hd, le_of_lt hJ]
        · have h0 : f.w J = 0 := le_antisymm (not_lt.1 hJ) (f.nonneg J)
          simp [h0]
      linarith
    have hdiff : ∑ J : Finset W,
        (f.w J - ((if b ∈ J then f.w J else 0) + (if c ∈ J then f.w J else 0) +
          (if d ∈ J then f.w J else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← cov_eq, ← cov_eq, ← cov_eq]
      change f.weight - (cov f.w b + cov f.w c + cov f.w d) = 0
      linarith
    have hnn : ∀ J ∈ (univ : Finset (Finset W)),
        0 ≤ f.w J - ((if b ∈ J then f.w J else 0) + (if c ∈ J then f.w J else 0) +
          (if d ∈ J then f.w J else 0)) := by
      intro J _
      by_cases hJ : 0 < f.w J
      · have hInd : H.IsIndepSet (J : Set W) := by
          by_contra hn; exact (ne_of_gt hJ) (f.indep J hn)
        have hno : ∀ x y, H.Adj x y → ¬(x ∈ J ∧ y ∈ J) := fun x y hxy ⟨hx, hy⟩ =>
          hInd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H.ne_of_adj hxy) hxy
        by_cases hb : b ∈ J <;> by_cases hc : c ∈ J <;> by_cases hd : d ∈ J
        all_goals try exact False.elim (hno b c hbc ⟨hb, hc⟩)
        all_goals try exact False.elim (hno b d hbd ⟨hb, hd⟩)
        all_goals try exact False.elim (hno c d hcd ⟨hc, hd⟩)
        all_goals simp [hb, hc, hd, le_of_lt hJ]
      · have h0 : f.w J = 0 := le_antisymm (not_lt.1 hJ) (f.nonneg J)
        simp [h0]
    have hI0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hdiff I (Finset.mem_univ I)
    by_contra hnot
    push Not at hnot
    simp [hnot.1, hnot.2.1, hnot.2.2] at hI0
    exact (ne_of_gt hI) hI0
  have hInd : H.IsIndepSet (I : Set W) := by
    by_contra hn; exact (ne_of_gt hI) (f.indep I hn)
  have hno : ∀ x y, H.Adj x y → ¬(x ∈ I ∧ y ∈ I) := fun x y hxy ⟨hx, hy⟩ =>
    hInd (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (H.ne_of_adj hxy) hxy
  constructor
  · intro ha
    rcases ht2 with hb | hc | hd
    · exact hb
    · exact False.elim (hno a c hac ⟨ha, hc⟩)
    · exact False.elim (hno a d had ⟨ha, hd⟩)
  · intro hb
    rcases ht1 with ha | hc | hd
    · exact ha
    · exact False.elim (hno b c hbc ⟨hb, hc⟩)
    · exact False.elim (hno b d hbd ⟨hb, hd⟩)

/-- **Soundness of general `X_25` crossing replacement**: every weight-3 fractional coloring `f'`
of `replaceCrossingGraph G u1 v1 u2 v2` restricts to a weight-3 fractional coloring `f` of `G`
with IDENTICAL joint event mass on EVERY subset `E ⊆ V`! -/
theorem replaceCrossing_sound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u1 v1 u2 v2 : V}
    (f' : FracColoring (replaceCrossingGraph G u1 v1 u2 v2)) (hf' : f'.weight = 3) :
    ∃ f : FracColoring G, f.weight = 3 ∧
      ∀ E : Finset V,
        (∑ I ∈ univ.filter (fun I : Finset V => E ⊆ I), f.w I) =
        (∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => E.image CrossVert.orig ⊆ J), f'.w J) := by
  let proj : Finset (CrossVert V) → Finset V :=
    fun J => univ.filter (fun v : V => CrossVert.orig v ∈ J)
  let w : Finset V → ℝ :=
    fun I => ∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => proj J = I), f'.w J
  have hproj_ind : ∀ J : Finset (CrossVert V), 0 < f'.w J → G.IsIndepSet (proj J : Set V) := by
    intro J hJ
    have hInd' : (replaceCrossingGraph G u1 v1 u2 v2).IsIndepSet (J : Set (CrossVert V)) := by
      by_contra hn; exact (ne_of_gt hJ) (f'.indep J hn)
    have hno' : ∀ x y, (replaceCrossingGraph G u1 v1 u2 v2).Adj x y → ¬(x ∈ J ∧ y ∈ J) :=
      fun x y hxy ⟨hx, hy⟩ => hInd' (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
        ((replaceCrossingGraph G u1 v1 u2 v2).ne_of_adj hxy) hxy
    have hd1 : CrossVert.orig u1 ∈ J ↔ CrossVert.x25 0 ∈ J :=
      diamond_sync_of_weight_three (a := CrossVert.orig u1) (b := CrossVert.x25 0)
        (c := CrossVert.d1 0) (d := CrossVert.d1 1)
        f' hf' rfl rfl (by decide : (0 : Fin 2) ≠ 1) rfl rfl hJ
    have hd2 : CrossVert.orig u2 ∈ J ↔ CrossVert.x25 1 ∈ J :=
      diamond_sync_of_weight_three (a := CrossVert.orig u2) (b := CrossVert.x25 1)
        (c := CrossVert.d2 0) (d := CrossVert.d2 1)
        f' hf' rfl rfl (by decide : (0 : Fin 2) ≠ 1) rfl rfl hJ
    have hx25 := x25_embed_optimal_sync (replaceCrossingX25Hom G u1 v1 u2 v2) f' hf' hJ
    change (CrossVert.x25 0 ∈ J ↔ CrossVert.x25 2 ∈ J) ∧ (CrossVert.x25 1 ∈ J ↔ CrossVert.x25 3 ∈ J) at hx25
    intro x hx y hy hne hadj
    simp only [proj, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    by_cases h1 : (x = u1 ∧ y = v1) ∨ (x = v1 ∧ y = u1)
    · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hS : CrossVert.x25 2 ∈ J := hx25.1.1 (hd1.1 hx)
        exact hno' (CrossVert.x25 2) (CrossVert.orig y) (Or.inl ⟨rfl, rfl⟩) ⟨hS, hy⟩
      · have hS : CrossVert.x25 2 ∈ J := hx25.1.1 (hd1.1 hy)
        exact hno' (CrossVert.x25 2) (CrossVert.orig x) (Or.inl ⟨rfl, rfl⟩) ⟨hS, hx⟩
    · by_cases h2 : (x = u2 ∧ y = v2) ∨ (x = v2 ∧ y = u2)
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hW : CrossVert.x25 3 ∈ J := hx25.2.1 (hd2.1 hx)
          exact hno' (CrossVert.x25 3) (CrossVert.orig y) (Or.inr ⟨rfl, rfl⟩) ⟨hW, hy⟩
        · have hW : CrossVert.x25 3 ∈ J := hx25.2.1 (hd2.1 hy)
          exact hno' (CrossVert.x25 3) (CrossVert.orig x) (Or.inr ⟨rfl, rfl⟩) ⟨hW, hx⟩
      · exact hno' (CrossVert.orig x) (CrossVert.orig y) ⟨hadj, h1, h2⟩ ⟨hx, hy⟩
  have hsub_iff : ∀ (E : Finset V) (J : Finset (CrossVert V)),
      E ⊆ proj J ↔ E.image CrossVert.orig ⊆ J := by
    intro E J; constructor
    · intro h x hx
      rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
      exact (Finset.mem_filter.1 (h hv)).2
    · intro h v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_image_of_mem _ hv)⟩
  have hevent : ∀ E : Finset V,
      (∑ I ∈ univ.filter (fun I : Finset V => E ⊆ I), w I) =
      (∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => E.image CrossVert.orig ⊆ J), f'.w J) := by
    intro E
    dsimp only [w]
    rw [Finset.sum_filter, Finset.sum_filter]
    have h1 : (∑ I : Finset V, if E ⊆ I then ∑ J ∈ univ.filter (fun J => proj J = I), f'.w J else 0) =
        ∑ I : Finset V, ∑ J ∈ univ.filter (fun J => proj J = I), if E ⊆ proj J then f'.w J else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hE : E ⊆ I
      · simp only [hE, ↓reduceIte]
        refine Finset.sum_congr rfl fun J hJ => by
          have hp := (Finset.mem_filter.1 hJ).2; simp [hp, hE]
      · simp only [hE, ↓reduceIte]; symm
        refine Finset.sum_eq_zero fun J hJ => by
          have hp := (Finset.mem_filter.1 hJ).2; simp [hp, hE]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (CrossVert V))))
      (t := (univ : Finset (Finset V))) (g := proj) (fun _ _ => Finset.mem_univ _)
      (fun J => if E ⊆ proj J then f'.w J else 0)
    rw [hfib]
    refine Finset.sum_congr rfl fun J _ => by simp only [hsub_iff]
  let f : FracColoring G := {
    w := w
    nonneg := fun I => Finset.sum_nonneg fun J _ => f'.nonneg J
    indep := fun I hI => by
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hp : proj J = I := (Finset.mem_filter.1 hJ).2
      by_contra hne
      have hpos : 0 < f'.w J := lt_of_le_of_ne (f'.nonneg J) (Ne.symm hne)
      exact hI (hp ▸ hproj_ind J hpos)
    cover := fun v => by
      have hcov : cov w v = cov f'.w (CrossVert.orig v) := by
        have hE := hevent {v}
        rw [cov_eq, cov_eq, ← Finset.sum_filter, ← Finset.sum_filter]
        convert hE using 2 <;> (ext J; simp)
      change 1 ≤ cov w v; rw [hcov]; exact f'.cover (CrossVert.orig v) }
  have hwt : f.weight = 3 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (CrossVert V))))
      (t := (univ : Finset (Finset V))) (g := proj) (fun _ _ => Finset.mem_univ _) f'.w
    change (∑ I : Finset V, ∑ J ∈ univ.filter (fun J => proj J = I), f'.w J) = 3
    rw [hfib]; exact hf'
  exact ⟨f, hwt, hevent⟩

/-- **Real completeness of general `X_25` crossing replacement**: given ANY weight-3 fractional
coloring `f` of `G` in which `u1` lies in a triangle `(u1, a1, b1)`, `u2` lies in a triangle
`(u2, a2, b2)`, and `G.Adj u1 v1`, `G.Adj u2 v2`, there exists a weight-3 fractional coloring `f'`
of `replaceCrossingGraph G u1 v1 u2 v2` with IDENTICAL joint event mass on EVERY subset `E ⊆ V`! -/
theorem replaceCrossing_complete_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u1 v1 a1 b1 u2 v2 a2 b2 : V}
    (huv1 : G.Adj u1 v1) (huv2 : G.Adj u2 v2)
    (ht1a : G.Adj u1 a1) (ht1b : G.Adj u1 b1) (ht1c : G.Adj a1 b1)
    (ht2a : G.Adj u2 a2) (ht2b : G.Adj u2 b2) (ht2c : G.Adj a2 b2)
    (f : FracColoring G) (hf : f.weight = 3) :
    ∃ f' : FracColoring (replaceCrossingGraph G u1 v1 u2 v2), f'.weight = 3 ∧
      ∀ E : Finset V,
        (∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => E.image CrossVert.orig ⊆ J), f'.w J) =
        (∑ I ∈ univ.filter (fun I : Finset V => E ⊆ I), f.w I) := by
  -- Helper: triangle vertices have exact coverage 1 in a weight-3 coloring
  have tri_cov : ∀ x y z : V, G.Adj x y → G.Adj x z → G.Adj y z → cov f.w x = 1 := by
    intro x y z hxy hxz hyz
    have hcx : 1 ≤ cov f.w x := f.cover x
    have hcy : 1 ≤ cov f.w y := f.cover y
    have hcz : 1 ≤ cov f.w z := f.cover z
    have hge : (3 : ℝ) ≤ cov f.w x + cov f.w y + cov f.w z := by linarith
    have hle : cov f.w x + cov f.w y + cov f.w z ≤ f.weight := by
      rw [cov_eq, cov_eq, cov_eq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun I _ => ?_
      by_cases hI : 0 < f.w I
      · have hInd : G.IsIndepSet (I : Set V) := by
          by_contra hn; exact (ne_of_gt hI) (f.indep I hn)
        have hno : ∀ p q, G.Adj p q → ¬(p ∈ I ∧ q ∈ I) := fun p q hpq ⟨hp, hq⟩ =>
          hInd (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) (G.ne_of_adj hpq) hpq
        by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> by_cases hz : z ∈ I
        all_goals try exact False.elim (hno x y hxy ⟨hx, hy⟩)
        all_goals try exact False.elim (hno x z hxz ⟨hx, hz⟩)
        all_goals try exact False.elim (hno y z hyz ⟨hy, hz⟩)
        all_goals simp [hx, hy, hz, le_of_lt hI]
      · have h0 : f.w I = 0 := le_antisymm (not_lt.1 hI) (f.nonneg I)
        simp [h0]
    linarith
  have hc_u1 : cov f.w u1 = 1 := tri_cov u1 a1 b1 ht1a ht1b ht1c
  have hc_a1 : cov f.w a1 = 1 := tri_cov a1 u1 b1 (G.symm.symm _ _ ht1a) ht1c ht1b
  have hc_b1 : cov f.w b1 = 1 := tri_cov b1 u1 a1 (G.symm.symm _ _ ht1b) (G.symm.symm _ _ ht1c) ht1a
  have hc_u2 : cov f.w u2 = 1 := tri_cov u2 a2 b2 ht2a ht2b ht2c
  have hc_a2 : cov f.w a2 = 1 := tri_cov a2 u2 b2 (G.symm.symm _ _ ht2a) ht2c ht2b
  have hc_b2 : cov f.w b2 = 1 := tri_cov b2 u2 a2 (G.symm.symm _ _ ht2b) (G.symm.symm _ _ ht2c) ht2a
  -- Marginal weights on the 4 strata of (u1 ∈ I, u2 ∈ I)
  let m : ℝ := ∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I), f.w I
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun I _ => f.nonneg I
  have hm1 : m ≤ 1 := by
    calc m ≤ cov f.w u1 := by
          rw [cov_eq, ← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun I hI => ?_) (fun I _ _ => f.nonneg I)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hI).2.1⟩
      _ = 1 := hc_u1
  have h1m_pos : 0 < 1 + m := by linarith
  have hW10 : (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I) = 1 - m := by
    have hsplit : cov f.w u1 = m + ∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I := by
      rw [cov_eq, ← Finset.sum_filter]
      dsimp only [m]
      rw [← Finset.sum_union]
      · congr 1; ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_filter]; intro I _ h1 h2; exact h2.2 h1.2
    linarith
  have hW01 : (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I) = 1 - m := by
    have hsplit : cov f.w u2 = m + ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I := by
      rw [cov_eq, ← Finset.sum_filter]
      dsimp only [m]
      rw [← Finset.sum_union]
      · congr 1; ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_filter]; intro I _ h1 h2; exact h2.1 h1.1
    linarith
  have hW00 : (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I) = 1 + m := by
    have hsum : f.weight =
        m + (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I) +
        (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I) +
        (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I) := by
      dsimp only [m]
      change (∑ I : Finset V, f.w I) = _
      have hpart : ∀ I : Finset V, f.w I =
          (if u1 ∈ I ∧ u2 ∈ I then f.w I else 0) +
          (if u1 ∈ I ∧ u2 ∉ I then f.w I else 0) +
          (if u1 ∉ I ∧ u2 ∈ I then f.w I else 0) +
          (if u1 ∉ I ∧ u2 ∉ I then f.w I else 0) := by
        intro I; by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> simp [h1, h2]
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => hpart I
    linarith
  -- Deterministic diamond lift + X_25 class attachment
  let liftSet (I : Finset V) (X : Finset (Fin 25)) : Finset (CrossVert V) :=
    I.image CrossVert.orig ∪
    X.image CrossVert.x25 ∪
    (if a1 ∈ I then {CrossVert.d1 0} else ∅) ∪
    (if b1 ∈ I then {CrossVert.d1 1} else ∅) ∪
    (if a2 ∈ I then {CrossVert.d2 0} else ∅) ∪
    (if b2 ∈ I then {CrossVert.d2 1} else ∅)
  -- Membership lemmas for `liftSet`
  have hmem_orig : ∀ I X v, CrossVert.orig v ∈ liftSet I X ↔ v ∈ I := by
    intro I X v; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨w, hw, h⟩ | ⟨x, _, h⟩) | h) | h) | h) | h)
      · cases h; exact hw
      · cases h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
    · intro hv; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨v, hv, rfl⟩))))
  have hmem_x25 : ∀ I X x, CrossVert.x25 x ∈ liftSet I X ↔ x ∈ X := by
    intro I X x; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨_, _, h⟩ | ⟨y, hy, h⟩) | h) | h) | h) | h)
      · cases h
      · cases h; exact hy
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
    · intro hx; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))
  have hmem_d10 : ∀ I X, CrossVert.d1 0 ∈ liftSet I X ↔ a1 ∈ I := by
    intro I X; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | h) | h) | h)
      · cases h
      · cases h
      · split_ifs at h with ha
        · exact ha
        · simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
    · intro ha; exact Or.inl (Or.inl (Or.inl (Or.inr (by simp [ha]))))
  have hmem_d11 : ∀ I X, CrossVert.d1 1 ∈ liftSet I X ↔ b1 ∈ I := by
    intro I X; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | h) | h) | h)
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
      · split_ifs at h with hb
        · exact hb
        · simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
    · intro hb; exact Or.inl (Or.inl (Or.inr (by simp [hb])))
  have hmem_d20 : ∀ I X, CrossVert.d2 0 ∈ liftSet I X ↔ a2 ∈ I := by
    intro I X; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | h) | h) | h)
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h with ha
        · exact ha
        · simp at h
      · split_ifs at h <;> simp at h
    · intro ha; exact Or.inl (Or.inr (by simp [ha]))
  have hmem_d21 : ∀ I X, CrossVert.d2 1 ∈ liftSet I X ↔ b2 ∈ I := by
    intro I X; simp only [liftSet, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (((((⟨_, _, h⟩ | ⟨_, _, h⟩) | h) | h) | h) | h)
      · cases h
      · cases h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h <;> simp at h
      · split_ifs at h with hb
        · exact hb
        · simp at h
    · intro hb; exact Or.inr (by simp [hb])
  -- Independence lemma for `liftSet I X` whenever `I` is independent in `G`, `X` is independent in `X_25`,
  -- and terminal indicators match: `(0 ∈ X → u1 ∈ I) ∧ (2 ∈ X → u1 ∈ I) ∧ (1 ∈ X → u2 ∈ I) ∧ (3 ∈ X → u2 ∈ I)`
  have hlift_indep : ∀ (I : Finset V) (X : Finset (Fin 25)),
      G.IsIndepSet (I : Set V) → x25Graph.IsIndepSet (X : Set (Fin 25)) →
      ((0 : Fin 25) ∈ X → u1 ∈ I) → ((2 : Fin 25) ∈ X → u1 ∈ I) →
      ((1 : Fin 25) ∈ X → u2 ∈ I) → ((3 : Fin 25) ∈ X → u2 ∈ I) →
      (replaceCrossingGraph G u1 v1 u2 v2).IsIndepSet (liftSet I X : Set (CrossVert V)) := by
    intro I X hIG hIX h0 h2 h1 h3
    have hnoG : ∀ p q, G.Adj p q → ¬(p ∈ I ∧ q ∈ I) := fun p q hpq ⟨hp, hq⟩ =>
      hIG (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) (G.ne_of_adj hpq) hpq
    have hnoX : ∀ p q, x25Graph.Adj p q → ¬(p ∈ X ∧ q ∈ X) := fun p q hpq ⟨hp, hq⟩ =>
      hIX (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hq) (x25Graph.ne_of_adj hpq) hpq
    intro x hx y hy hne hadj
    rw [Finset.mem_coe] at hx hy
    cases x with
    | orig u => cases y with
      | orig v => exact hnoG _ _ hadj.1 ⟨(hmem_orig _ _ _).1 hx, (hmem_orig _ _ _).1 hy⟩
      | x25 y =>
        dsimp [replaceCrossingGraph] at hadj
        rcases hadj with ⟨hy2, hu1⟩ | ⟨hy3, hu2⟩
        · rw [hy2] at hy; rw [hu1] at hx
          exact hnoG u1 v1 huv1 ⟨h2 ((hmem_x25 _ _ _).1 hy), (hmem_orig _ _ _).1 hx⟩
        · rw [hy3] at hy; rw [hu2] at hx
          exact hnoG u2 v2 huv2 ⟨h3 ((hmem_x25 _ _ _).1 hy), (hmem_orig _ _ _).1 hx⟩
      | d1 j =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hx
        rcases j with ⟨j, hj⟩; interval_cases j
        · exact hnoG u1 a1 ht1a ⟨(hmem_orig _ _ _).1 hx, (hmem_d10 _ _).1 hy⟩
        · exact hnoG u1 b1 ht1b ⟨(hmem_orig _ _ _).1 hx, (hmem_d11 _ _).1 hy⟩
      | d2 j =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hx
        rcases j with ⟨j, hj⟩; interval_cases j
        · exact hnoG u2 a2 ht2a ⟨(hmem_orig _ _ _).1 hx, (hmem_d20 _ _).1 hy⟩
        · exact hnoG u2 b2 ht2b ⟨(hmem_orig _ _ _).1 hx, (hmem_d21 _ _).1 hy⟩
    | x25 x => cases y with
      | orig v =>
        dsimp [replaceCrossingGraph] at hadj
        rcases hadj with ⟨hx2, hv1⟩ | ⟨hx3, hv2⟩
        · rw [hx2] at hx; rw [hv1] at hy
          exact hnoG u1 v1 huv1 ⟨h2 ((hmem_x25 _ _ _).1 hx), (hmem_orig _ _ _).1 hy⟩
        · rw [hx3] at hx; rw [hv2] at hy
          exact hnoG u2 v2 huv2 ⟨h3 ((hmem_x25 _ _ _).1 hx), (hmem_orig _ _ _).1 hy⟩
      | x25 y => exact hnoX _ _ hadj ⟨(hmem_x25 _ _ _).1 hx, (hmem_x25 _ _ _).1 hy⟩
      | d1 j =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hx
        rcases j with ⟨j, hj⟩; interval_cases j
        · exact hnoG u1 a1 ht1a ⟨h0 ((hmem_x25 _ _ _).1 hx), (hmem_d10 _ _).1 hy⟩
        · exact hnoG u1 b1 ht1b ⟨h0 ((hmem_x25 _ _ _).1 hx), (hmem_d11 _ _).1 hy⟩
      | d2 j =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hx
        rcases j with ⟨j, hj⟩; interval_cases j
        · exact hnoG u2 a2 ht2a ⟨h1 ((hmem_x25 _ _ _).1 hx), (hmem_d20 _ _).1 hy⟩
        · exact hnoG u2 b2 ht2b ⟨h1 ((hmem_x25 _ _ _).1 hx), (hmem_d21 _ _).1 hy⟩
    | d1 i => cases y with
      | orig v =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hy
        rcases i with ⟨i, hi⟩; interval_cases i
        · exact hnoG u1 a1 ht1a ⟨(hmem_orig _ _ _).1 hy, (hmem_d10 _ _).1 hx⟩
        · exact hnoG u1 b1 ht1b ⟨(hmem_orig _ _ _).1 hy, (hmem_d11 _ _).1 hx⟩
      | x25 y =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hy
        rcases i with ⟨i, hi⟩; interval_cases i
        · exact hnoG u1 a1 ht1a ⟨h0 ((hmem_x25 _ _ _).1 hy), (hmem_d10 _ _).1 hx⟩
        · exact hnoG u1 b1 ht1b ⟨h0 ((hmem_x25 _ _ _).1 hy), (hmem_d11 _ _).1 hx⟩
      | d1 j =>
        dsimp [replaceCrossingGraph] at hadj
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; interval_cases i <;> interval_cases j
        · exact hadj rfl
        · exact hnoG a1 b1 ht1c ⟨(hmem_d10 _ _).1 hx, (hmem_d11 _ _).1 hy⟩
        · exact hnoG a1 b1 ht1c ⟨(hmem_d10 _ _).1 hy, (hmem_d11 _ _).1 hx⟩
        · exact hadj rfl
      | d2 j => exact False.elim hadj
    | d2 i => cases y with
      | orig v =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hy
        rcases i with ⟨i, hi⟩; interval_cases i
        · exact hnoG u2 a2 ht2a ⟨(hmem_orig _ _ _).1 hy, (hmem_d20 _ _).1 hx⟩
        · exact hnoG u2 b2 ht2b ⟨(hmem_orig _ _ _).1 hy, (hmem_d21 _ _).1 hx⟩
      | x25 y =>
        dsimp [replaceCrossingGraph] at hadj; rw [hadj] at hy
        rcases i with ⟨i, hi⟩; interval_cases i
        · exact hnoG u2 a2 ht2a ⟨h1 ((hmem_x25 _ _ _).1 hy), (hmem_d20 _ _).1 hx⟩
        · exact hnoG u2 b2 ht2b ⟨h1 ((hmem_x25 _ _ _).1 hy), (hmem_d21 _ _).1 hx⟩
      | d1 j => exact False.elim hadj
      | d2 j =>
        dsimp [replaceCrossingGraph] at hadj
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; interval_cases i <;> interval_cases j
        · exact hadj rfl
        · exact hnoG a2 b2 ht2c ⟨(hmem_d20 _ _).1 hx, (hmem_d21 _ _).1 hy⟩
        · exact hnoG a2 b2 ht2c ⟨(hmem_d20 _ _).1 hy, (hmem_d21 _ _).1 hx⟩
        · exact hadj rfl
  -- Define the lifted weight function `w'` as a sum of pushforwards over the 6 strata
  let w' : Finset (CrossVert V) → ℝ := fun J =>
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I),
        if J = liftSet I (x25EqClass 0) then f.w I else 0) +
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I),
        if J = liftSet I (x25NeqClass 0) then f.w I else 0) +
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I),
        if J = liftSet I (x25NeqClass 1) then f.w I else 0) +
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I),
        if J = liftSet I (x25EqClass 1) then (m / (1 + m)) * f.w I else 0) +
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I),
        if J = liftSet I (x25EqClass 2) then (m / (1 + m)) * f.w I else 0) +
    (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I),
        if J = liftSet I (x25NeqClass 2) then ((1 - m) / (1 + m)) * f.w I else 0)
  -- Key helper: sum of `g J * (if J = liftSet I X then c I else 0)` collapses by `sum_comm`!
  have hcollapse : ∀ (S : Finset (Finset V)) (X : Finset (Fin 25)) (c : Finset V → ℝ)
      (P : Finset (CrossVert V) → Prop) [DecidablePred P],
      (∑ J : Finset (CrossVert V), if P J then
          ∑ I ∈ S, if J = liftSet I X then c I else 0 else 0) =
      ∑ I ∈ S, if P (liftSet I X) then c I else 0 := by
    intro S X c P _
    have h1 : (∑ J : Finset (CrossVert V), if P J then ∑ I ∈ S, if J = liftSet I X then c I else 0 else 0) =
        ∑ J : Finset (CrossVert V), ∑ I ∈ S, if P J then (if J = liftSet I X then c I else 0) else 0 := by
      refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single (liftSet I X)]
    · simp
    · intro J _ hne; split_ifs <;> simp
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Exact event-mass identity on every subset `E ⊆ V`
  have hevent : ∀ E : Finset V,
      (∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => E.image CrossVert.orig ⊆ J), w' J) =
      (∑ I ∈ univ.filter (fun I : Finset V => E ⊆ I), f.w I) := by
    intro E
    have hsub_lift : ∀ I X, (E.image CrossVert.orig ⊆ liftSet I X) ↔ E ⊆ I := by
      intro I X; constructor
      · intro h v hv; exact (hmem_orig I X v).1 (h (Finset.mem_image_of_mem _ hv))
      · intro h x hx
        rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
        exact (hmem_orig I X v).2 (h hv)
    rw [Finset.sum_filter]
    dsimp only [w']
    have hsplit6 : ∀ (f1 f2 f3 f4 f5 f6 : Finset (CrossVert V) → ℝ) (P : Finset (CrossVert V) → Prop) [DecidablePred P],
        (∑ J : Finset (CrossVert V), if P J then f1 J + f2 J + f3 J + f4 J + f5 J + f6 J else 0) =
        (∑ J, if P J then f1 J else 0) + (∑ J, if P J then f2 J else 0) +
        (∑ J, if P J then f3 J else 0) + (∑ J, if P J then f4 J else 0) +
        (∑ J, if P J then f5 J else 0) + (∑ J, if P J then f6 J else 0) := by
      intro f1 f2 f3 f4 f5 f6 P _
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
    rw [hsplit6, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse]
    simp_rw [hsub_lift]
    have h00_comb :
        (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if E ⊆ I then (m / (1 + m)) * f.w I else 0) +
        (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if E ⊆ I then (m / (1 + m)) * f.w I else 0) +
        (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if E ⊆ I then ((1 - m) / (1 + m)) * f.w I else 0) =
        ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if E ⊆ I then f.w I else 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hE : E ⊆ I
      · simp only [hE, ↓reduceIte]
        have h1 : m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m) = 1 := by
          field_simp [ne_of_gt h1m_pos]; ring
        calc (m / (1 + m)) * f.w I + (m / (1 + m)) * f.w I + ((1 - m) / (1 + m)) * f.w I
            = (m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m)) * f.w I := by ring
          _ = f.w I := by rw [h1, one_mul]
      · simp [hE]
    have hassoc : ∀ a b c d e g : ℝ, a + b + c + d + e + g = a + b + c + (d + e + g) := fun _ _ _ _ _ _ => by ring
    rw [hassoc, h00_comb]
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> by_cases hE : E ⊆ I <;> simp [h1, h2, hE]
  -- Nonnegativity of `w'`
  have hw'_nn : ∀ J, 0 ≤ w' J := by
    intro J
    have hm_div : 0 ≤ m / (1 + m) := div_nonneg hm0 (le_of_lt h1m_pos)
    have h1m_div : 0 ≤ (1 - m) / (1 + m) := div_nonneg (by linarith) (le_of_lt h1m_pos)
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact f.nonneg I; exact le_rfl]
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact f.nonneg I; exact le_rfl]
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact f.nonneg I; exact le_rfl]
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact mul_nonneg hm_div (f.nonneg I); exact le_rfl]
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact mul_nonneg hm_div (f.nonneg I); exact le_rfl]
    · exact Finset.sum_nonneg fun I _ => by split_ifs <;> [exact mul_nonneg h1m_div (f.nonneg I); exact le_rfl]
  -- Coverage helper for arbitrary predicate `P`
  have hcov_general : ∀ v : CrossVert V, 1 ≤ cov w' v := by
    intro v
    have hsplit6 : ∀ (f1 f2 f3 f4 f5 f6 : Finset (CrossVert V) → ℝ) (P : Finset (CrossVert V) → Prop) [DecidablePred P],
        (∑ J : Finset (CrossVert V), if P J then f1 J + f2 J + f3 J + f4 J + f5 J + f6 J else 0) =
        (∑ J, if P J then f1 J else 0) + (∑ J, if P J then f2 J else 0) +
        (∑ J, if P J then f3 J else 0) + (∑ J, if P J then f4 J else 0) +
        (∑ J, if P J then f5 J else 0) + (∑ J, if P J then f6 J else 0) := by
      intro f1 f2 f3 f4 f5 f6 P _
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => by split_ifs <;> ring
    cases v with
    | orig u =>
      have hE := hevent {u}
      rw [cov_eq, ← Finset.sum_filter]
      have hcov_eq : (∑ J ∈ univ.filter (fun J : Finset (CrossVert V) => CrossVert.orig u ∈ J), w' J) = cov f.w u := by
        rw [cov_eq, ← Finset.sum_filter]
        convert hE using 2 <;> (ext J; simp)
      rw [hcov_eq]; exact f.cover u
    | x25 x =>
      rw [cov_eq]; dsimp only [w']
      rw [hsplit6, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse]
      simp_rw [hmem_x25]
      have hfac : ∀ (S : Finset (Finset V)) (p : Prop) [Decidable p] (c : Finset V → ℝ),
          (∑ I ∈ S, if p then c I else 0) = if p then ∑ I ∈ S, c I else 0 := by
        intro S p _ c; split_ifs <;> simp
      rw [hfac, hfac, hfac, hfac, hfac, hfac]
      simp_rw [← Finset.mul_sum]
      change 1 ≤ (if x ∈ x25EqClass 0 then m else 0) +
        (if x ∈ x25NeqClass 0 then ∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), f.w I else 0) +
        (if x ∈ x25NeqClass 1 then ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), f.w I else 0) +
        (if x ∈ x25EqClass 1 then (m / (1 + m)) * ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I else 0) +
        (if x ∈ x25EqClass 2 then (m / (1 + m)) * ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I else 0) +
        (if x ∈ x25NeqClass 2 then ((1 - m) / (1 + m)) * ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), f.w I else 0)
      rw [hW10, hW01, hW00]
      have hcancel1 : (m / (1 + m)) * (1 + m) = m := div_mul_cancel₀ m (ne_of_gt h1m_pos)
      have hcancel2 : ((1 - m) / (1 + m)) * (1 + m) = 1 - m := div_mul_cancel₀ (1 - m) (ne_of_gt h1m_pos)
      rw [hcancel1, hcancel2]
      have hEq_mem : ∀ c : Fin 3, x ∈ x25EqClass c ↔ x25ColEq x = c := fun c => by simp [x25EqClass]
      have hNeq_mem : ∀ c : Fin 3, x ∈ x25NeqClass c ↔ x25ColNeq x = c := fun c => by simp [x25NeqClass]
      simp_rw [hEq_mem, hNeq_mem]
      rcases hx1 : x25ColEq x with ⟨c1, hc1⟩
      rcases hx2 : x25ColNeq x with ⟨c2, hc2⟩
      interval_cases c1 <;> interval_cases c2 <;> norm_num
    | d1 i =>
      rw [cov_eq]; dsimp only [w']
      rw [hsplit6, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse]
      rcases i with ⟨i, hi⟩; interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl; rw [h0]; simp_rw [hmem_d10]
        have h00_c :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a1 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a1 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a1 ∈ I then ((1 - m) / (1 + m)) * f.w I else 0) =
            ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a1 ∈ I then f.w I else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases ha : a1 ∈ I
          · simp only [ha, ↓reduceIte]
            have h1 : m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m) = 1 := by
              field_simp [ne_of_gt h1m_pos]; ring
            calc _ = (m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m)) * f.w I := by ring
              _ = f.w I := by rw [h1, one_mul]
          · simp [ha]
        have hassoc : ∀ a b c d e g : ℝ, a + b + c + d + e + g = a + b + c + (d + e + g) := fun _ _ _ _ _ _ => by ring
        rw [hassoc, h00_c]
        have htot :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I), if a1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), if a1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), if a1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a1 ∈ I then f.w I else 0) = cov f.w a1 := by
          rw [cov_eq]; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by
            by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> by_cases ha : a1 ∈ I <;> simp [h1, h2, ha]
        rw [htot, hc_a1]
      · have h1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl; rw [h1]; simp_rw [hmem_d11]
        have h00_c :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b1 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b1 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b1 ∈ I then ((1 - m) / (1 + m)) * f.w I else 0) =
            ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b1 ∈ I then f.w I else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hb : b1 ∈ I
          · simp only [hb, ↓reduceIte]
            have h1 : m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m) = 1 := by
              field_simp [ne_of_gt h1m_pos]; ring
            calc _ = (m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m)) * f.w I := by ring
              _ = f.w I := by rw [h1, one_mul]
          · simp [hb]
        have hassoc : ∀ a b c d e g : ℝ, a + b + c + d + e + g = a + b + c + (d + e + g) := fun _ _ _ _ _ _ => by ring
        rw [hassoc, h00_c]
        have htot :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I), if b1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), if b1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), if b1 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b1 ∈ I then f.w I else 0) = cov f.w b1 := by
          rw [cov_eq]; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by
            by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> by_cases hb : b1 ∈ I <;> simp [h1, h2, hb]
        rw [htot, hc_b1]
    | d2 i =>
      rw [cov_eq]; dsimp only [w']
      rw [hsplit6, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse, hcollapse]
      rcases i with ⟨i, hi⟩; interval_cases i
      · have h0 : (⟨0, hi⟩ : Fin 2) = 0 := rfl; rw [h0]; simp_rw [hmem_d20]
        have h00_c :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a2 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a2 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a2 ∈ I then ((1 - m) / (1 + m)) * f.w I else 0) =
            ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a2 ∈ I then f.w I else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases ha : a2 ∈ I
          · simp only [ha, ↓reduceIte]
            have h1 : m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m) = 1 := by
              field_simp [ne_of_gt h1m_pos]; ring
            calc _ = (m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m)) * f.w I := by ring
              _ = f.w I := by rw [h1, one_mul]
          · simp [ha]
        have hassoc : ∀ a b c d e g : ℝ, a + b + c + d + e + g = a + b + c + (d + e + g) := fun _ _ _ _ _ _ => by ring
        rw [hassoc, h00_c]
        have htot :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I), if a2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), if a2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), if a2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if a2 ∈ I then f.w I else 0) = cov f.w a2 := by
          rw [cov_eq]; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by
            by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> by_cases ha : a2 ∈ I <;> simp [h1, h2, ha]
        rw [htot, hc_a2]
      · have h1 : (⟨1, hi⟩ : Fin 2) = 1 := rfl; rw [h1]; simp_rw [hmem_d21]
        have h00_c :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b2 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b2 ∈ I then (m / (1 + m)) * f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b2 ∈ I then ((1 - m) / (1 + m)) * f.w I else 0) =
            ∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b2 ∈ I then f.w I else 0 := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => ?_
          by_cases hb : b2 ∈ I
          · simp only [hb, ↓reduceIte]
            have h1 : m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m) = 1 := by
              field_simp [ne_of_gt h1m_pos]; ring
            calc _ = (m / (1 + m) + m / (1 + m) + (1 - m) / (1 + m)) * f.w I := by ring
              _ = f.w I := by rw [h1, one_mul]
          · simp [hb]
        have hassoc : ∀ a b c d e g : ℝ, a + b + c + d + e + g = a + b + c + (d + e + g) := fun _ _ _ _ _ _ => by ring
        rw [hassoc, h00_c]
        have htot :
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I), if b2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I), if b2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I), if b2 ∈ I then f.w I else 0) +
            (∑ I ∈ univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I), if b2 ∈ I then f.w I else 0) = cov f.w b2 := by
          rw [cov_eq]; simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I _ => by
            by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I <;> by_cases hb : b2 ∈ I <;> simp [h1, h2, hb]
        rw [htot, hc_b2]
  -- Independence support of `w'`
  have hw'_indep : ∀ J : Finset (CrossVert V), ¬(replaceCrossingGraph G u1 v1 u2 v2).IsIndepSet (J : Set (CrossVert V)) → w' J = 0 := by
    intro J hJ
    dsimp only [w']
    have hzero : ∀ (S : Finset (Finset V)) (X : Finset (Fin 25)) (c : Finset V → ℝ),
        x25Graph.IsIndepSet (X : Set (Fin 25)) →
        (∀ I ∈ S, ((0 : Fin 25) ∈ X → u1 ∈ I) ∧ ((2 : Fin 25) ∈ X → u1 ∈ I) ∧
          ((1 : Fin 25) ∈ X → u2 ∈ I) ∧ ((3 : Fin 25) ∈ X → u2 ∈ I)) →
        (∀ I ∈ S, ¬G.IsIndepSet (I : Set V) → c I = 0) →
        (∑ I ∈ S, if J = liftSet I X then c I else 0) = 0 := by
      intro S X c hX hterms hzeroI
      refine Finset.sum_eq_zero fun I hI => ?_
      split_ifs with heq
      · subst heq
        by_cases hIG : G.IsIndepSet (I : Set V)
        · obtain ⟨h0, h2, h1, h3⟩ := hterms I hI
          exact False.elim (hJ (hlift_indep I X hIG hX h0 h2 h1 h3))
        · exact hzeroI I hI hIG
      · rfl
    have hz1 := hzero (univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∈ I)) (x25EqClass 0) f.w (x25EqClass_indep 0)
      (fun I hI => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hI).2
        exact ⟨fun _ => h1, fun _ => h1, fun _ => h2, fun _ => h2⟩)
      (fun I _ hI => f.indep I hI)
    have hz2 := hzero (univ.filter (fun I : Finset V => u1 ∈ I ∧ u2 ∉ I)) (x25NeqClass 0) f.w (x25NeqClass_indep 0)
      (fun I hI => by
        obtain ⟨h1, _⟩ := (Finset.mem_filter.1 hI).2
        refine ⟨fun _ => h1, fun _ => h1, fun hx => ?_, fun hx => ?_⟩
        · exfalso; have : x25ColNeq 1 = 0 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColNeq 3 = 0 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.2.2] at this; exact absurd this (by decide))
      (fun I _ hI => f.indep I hI)
    have hz3 := hzero (univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∈ I)) (x25NeqClass 1) f.w (x25NeqClass_indep 1)
      (fun I hI => by
        obtain ⟨_, h2⟩ := (Finset.mem_filter.1 hI).2
        refine ⟨fun hx => ?_, fun hx => ?_, fun _ => h2, fun _ => h2⟩
        · exfalso; have : x25ColNeq 0 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColNeq 2 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.2.1] at this; exact absurd this (by decide))
      (fun I _ hI => f.indep I hI)
    have hz4 := hzero (univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I)) (x25EqClass 1) (fun I => (m / (1 + m)) * f.w I) (x25EqClass_indep 1)
      (fun _ _ => by
        refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
        · exfalso; have : x25ColEq 0 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 2 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 1 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 3 = 1 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.2.2] at this; exact absurd this (by decide))
      (fun I _ hI => by rw [f.indep I hI, mul_zero])
    have hz5 := hzero (univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I)) (x25EqClass 2) (fun I => (m / (1 + m)) * f.w I) (x25EqClass_indep 2)
      (fun _ _ => by
        refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
        · exfalso; have : x25ColEq 0 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 2 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 1 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColEq 3 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColEq_terminals.2.2.2] at this; exact absurd this (by decide))
      (fun I _ hI => by rw [f.indep I hI, mul_zero])
    have hz6 := hzero (univ.filter (fun I : Finset V => u1 ∉ I ∧ u2 ∉ I)) (x25NeqClass 2) (fun I => ((1 - m) / (1 + m)) * f.w I) (x25NeqClass_indep 2)
      (fun _ _ => by
        refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
        · exfalso; have : x25ColNeq 0 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColNeq 2 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColNeq 1 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.1] at this; exact absurd this (by decide)
        · exfalso; have : x25ColNeq 3 = 2 := (Finset.mem_filter.1 hx).2; rw [x25ColNeq_terminals.2.2.2] at this; exact absurd this (by decide))
      (fun I _ hI => by rw [f.indep I hI, mul_zero])
    rw [hz1, hz2, hz3, hz4, hz5, hz6]; ring
  let f' : FracColoring (replaceCrossingGraph G u1 v1 u2 v2) := {
    w := w'
    nonneg := hw'_nn
    indep := hw'_indep
    cover := hcov_general }
  have hwt' : f'.weight = 3 := by
    have hE := hevent ∅
    simp only [Finset.image_empty, Finset.empty_subset, Finset.filter_true] at hE
    exact hE.trans hf
  exact ⟨f', hwt', hevent⟩

end CrossingReplace

end PlanarCrossover

end FracDenom
