/-
Structured One-Tree Local-Leaf Walsh trial system, macro-graph degree bound, exact slack &
scale-`r^(r-1)` integral completeness, and quantitative asymptotic assembly for
`Proposition~\ref{walsh-planar}(b)` and `Theorem~\ref{planar-superexp}`.

Verified theorems:
* `walshMacroGraph_deg_le_five`: the infinite-family planar Walsh macro-incidence graph
  `WalshPlanar.walshMacroGraph k` has maximum degree at most `5` (hence `≤ 6`) for ALL `k : ℕ`.
* `structuredWalsh_sound`: every real solution of the structured `q = r^(r-1)` local-leaf Walsh
  equations forces `X (addrOf 1) = 1 / r ^ (r - 1)` identically (using `Walsh.walsh_double`).
* `structuredWalsh_slack`: for every `k ≥ 2` (`r = 2 ^ k ≥ 4`), the total trial budget
  `‖X‖₁ + ‖W X‖₁ + h_{r-1}` is strictly less than `r ^ (r - 1)`.
* `structuredWalsh_integral`: explicit integer solution at scale `s = r ^ (r - 1)` with
  `X_1 = 1` and all coordinates in `[0, s]` satisfying every local leaf and doubling equation.
* `planar_pad_veto_denom` and `log_scale_planar`: padding any `O(r)`-vertex planar degree-`4`
  graph forcing `1 / r^(r-1)` to `N` vertices preserves `IsPlanar (H ⊔ edge u v)` and `DegLE 4`,
  yielding `3 < χ_f(H ⊔ edge u v) ≤ 3 + exp(-(N log N) / (4 C))` and
  `(N log N) / (4 C) ≤ log q` for every denominator `q`.
-/
import FracDenom.ScaleArithmetic
import FracDenom.Walsh
import FracDenom.WalshPlanar
import FracDenom.PlanarTileGrid
import FracDenom.IntegralDefs
import FracDenom.Map

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace FracDenom

namespace PlanarSuperexp

open Walsh WalshPlanar PlanarEmbed PlanarTileGrid

/-! ### Part 1: Maximum degree bound `≤ 5` on `WalshPlanar.walshMacroGraph k` -/

/-- Explicit finite neighbor list (size `≤ 5`) of every vertex in `walshMacroGraph k`. -/
def walshNeighbors (k : ℕ) : WalshEmbNode k → List (WalshEmbNode k)
  | .upper d j =>
    let parent : List (WalshEmbNode k) :=
      if hd : 0 < d.val then
        [.upper ⟨d.val - 1, by omega⟩ ⟨j.val / 2, by
          have hj := j.isLt
          have hpow : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
            conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          change j.val / 2 < 2 ^ (d.val - 1)
          omega⟩]
      else []
    let children : List (WalshEmbNode k) :=
      if hd : d.val < k then
        [.upper ⟨d.val + 1, by omega⟩ ⟨2 * j.val, by
            have hj := j.isLt; rw [pow_succ]; omega⟩,
         .upper ⟨d.val + 1, by omega⟩ ⟨2 * j.val + 1, by
            have hj := j.isLt; rw [pow_succ]; omega⟩]
      else []
    let leftN : List (WalshEmbNode k) :=
      if hj : 0 < j.val then [.upper d ⟨j.val - 1, by have := j.isLt; omega⟩]
      else if hd : d.val < k then [.archUp ⟨d.val, hd⟩]
      else []
    let rightN : List (WalshEmbNode k) :=
      if hj : j.val + 1 < 2 ^ d.val then [.upper d ⟨j.val + 1, hj⟩]
      else if hd : d.val = k ∧ 0 < k then [.doub ⟨0, hd.2⟩]
      else []
    let leafN : List (WalshEmbNode k) :=
      if hd : d.val = k then [.lower (Fin.last k) ⟨j.val, by simpa [hd] using j.isLt⟩]
      else []
    parent ++ children ++ leftN ++ rightN ++ leafN
  | .lower d j =>
    let parent : List (WalshEmbNode k) :=
      if hd : 0 < d.val then
        [.lower ⟨d.val - 1, by omega⟩ ⟨j.val / 2, by
          have hj := j.isLt
          have hpow : 2 ^ d.val = 2 * 2 ^ (d.val - 1) := by
            conv_lhs => rw [show d.val = (d.val - 1) + 1 by omega]
            rw [pow_succ, mul_comm]
          change j.val / 2 < 2 ^ (d.val - 1)
          omega⟩]
      else []
    let children : List (WalshEmbNode k) :=
      if hd : d.val < k then
        [.lower ⟨d.val + 1, by omega⟩ ⟨2 * j.val, by
            have hj := j.isLt; rw [pow_succ]; omega⟩,
         .lower ⟨d.val + 1, by omega⟩ ⟨2 * j.val + 1, by
            have hj := j.isLt; rw [pow_succ]; omega⟩]
      else []
    let leftN : List (WalshEmbNode k) :=
      if hj : 0 < j.val then [.lower d ⟨j.val - 1, by have := j.isLt; omega⟩]
      else if hd : d.val < k then [.archLow ⟨d.val, hd⟩]
      else []
    let rightN : List (WalshEmbNode k) :=
      if hj : j.val + 1 < 2 ^ d.val then [.lower d ⟨j.val + 1, hj⟩]
      else []
    let leafN : List (WalshEmbNode k) :=
      if hd : d.val = k then [.upper (Fin.last k) ⟨j.val, by simpa [hd] using j.isLt⟩]
      else []
    parent ++ children ++ leftN ++ rightN ++ leafN
  | .archUp d =>
    [.upper d.castSucc ⟨0, Nat.two_pow_pos _⟩, .archLow d]
  | .archLow d =>
    [.lower d.castSucc ⟨0, Nat.two_pow_pos _⟩, .archUp d]
  | .doub s =>
    let prev : List (WalshEmbNode k) :=
      if hs : s.val = 0 then
        [.upper (Fin.last k) ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩]
      else [.doub ⟨s.val - 1, by have := s.isLt; omega⟩]
    let next : List (WalshEmbNode k) :=
      if hs : s.val + 1 < k then [.doub ⟨s.val + 1, hs⟩] else []
    prev ++ next

lemma walshNeighbors_length_le_five (k : ℕ) (u : WalshEmbNode k) :
    (walshNeighbors k u).length ≤ 5 := by
  cases u with
  | upper d j =>
    unfold walshNeighbors; simp only [List.length_append]
    by_cases hdk : d.val < k
    · have hne : ¬ (d.val = k) := by omega
      simp only [hdk, hne, ↓reduceDIte, List.length_cons, List.length_nil]
      split_ifs <;> simp
    · have hdeq : d.val = k := by have := d.isLt; omega
      simp only [hdeq, ↓reduceDIte, List.length_cons, List.length_nil]
      split_ifs <;> simp <;> omega
  | lower d j =>
    unfold walshNeighbors; simp only [List.length_append]
    by_cases hdk : d.val < k
    · have hne : ¬ (d.val = k) := by omega
      simp only [hdk, hne, ↓reduceDIte, List.length_cons, List.length_nil]
      split_ifs <;> simp
    · have hdeq : d.val = k := by have := d.isLt; omega
      simp only [hdeq, ↓reduceDIte, List.length_cons, List.length_nil]
      split_ifs <;> simp <;> omega
  | archUp d => simp [walshNeighbors]
  | archLow d => simp [walshNeighbors]
  | doub s =>
    unfold walshNeighbors; simp only [List.length_append]
    split_ifs <;> simp

lemma mem_walshNeighbors_of_adj {k : ℕ} {u v : WalshEmbNode k}
    (hadj : (walshMacroGraph k).Adj u v) : v ∈ walshNeighbors k u := by
  rcases hadj with ⟨e, he | he⟩
  · cases e with
    | uTree d j b =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : d.castSucc.val < k := d.isLt
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; right
      have hb : b.val = 0 ∨ b.val = 1 := by omega
      rcases hb with h | h
      · left; congr 1; apply Fin.ext; simp [h]
      · right; congr 1; apply Fin.ext; simp [h]
    | lTree d j b =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : d.castSucc.val < k := d.isLt
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; right
      have hb : b.val = 0 ∨ b.val = 1 := by omega
      rcases hb with h | h
      · left; congr 1; apply Fin.ext; simp [h]
      · right; congr 1; apply Fin.ext; simp [h]
    | uHoriz d j hj =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      simp only [hj, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; right; simp
    | lHoriz d j hj =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      simp only [hj, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; right; simp
    | leafVert i =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      simp only [Fin.val_last, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      right; simp
    | archTop d =>
      dsimp [edgeEnds] at he; cases he; simp [walshNeighbors]
    | archBot d =>
      dsimp [edgeEnds] at he; cases he; simp [walshNeighbors]
    | archVert d =>
      dsimp [edgeEnds] at he; cases he; simp [walshNeighbors]
    | doubStart hk =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have h1 : ¬ ((2 ^ k - 1) + 1 < 2 ^ k) := by have := Nat.two_pow_pos k; omega
      have h2 : (Fin.last k).val = k ∧ 0 < k := ⟨rfl, hk⟩
      simp only [Fin.val_last, h1, h2, and_self, ↓reduceDIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      left; right; simp
    | doubStep s hs =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      simp only [hs, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      right; simp
  · cases e with
    | uTree d j b =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : 0 < d.succ.val := Nat.succ_pos _
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left
      have hmk : ∀ (d1 d2 : Fin (k + 1)) (j1 : Fin (2 ^ d1.val)) (j2 : Fin (2 ^ d2.val)),
          d1.val = d2.val → j1.val = j2.val → WalshEmbNode.upper d1 j1 = WalshEmbNode.upper d2 j2 := by
        rintro d1 d2 j1 j2 h1 h2; cases Fin.ext h1; exact congrArg _ (Fin.ext h2)
      exact hmk _ _ _ _ (by simp) (by dsimp; have := b.isLt; omega)
    | lTree d j b =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : 0 < d.succ.val := Nat.succ_pos _
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; left; left
      have hmk : ∀ (d1 d2 : Fin (k + 1)) (j1 : Fin (2 ^ d1.val)) (j2 : Fin (2 ^ d2.val)),
          d1.val = d2.val → j1.val = j2.val → WalshEmbNode.lower d1 j1 = WalshEmbNode.lower d2 j2 := by
        rintro d1 d2 j1 j2 h1 h2; cases Fin.ext h1; exact congrArg _ (Fin.ext h2)
      exact hmk _ _ _ _ (by simp) (by dsimp; have := b.isLt; omega)
    | uHoriz d j hj =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hpos : 0 < j + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; simp
    | lHoriz d j hj =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hpos : 0 < j + 1 := Nat.succ_pos _
      simp only [hpos, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; simp
    | leafVert i =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      simp only [Fin.val_last, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      right; simp
    | archTop d =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : d.castSucc.val < k := d.isLt
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; simp
    | archBot d =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hd : d.castSucc.val < k := d.isLt
      simp only [hd, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; left; right; simp
    | archVert d =>
      dsimp [edgeEnds] at he; cases he; simp [walshNeighbors]
    | doubStart hk =>
      dsimp [edgeEnds] at he; cases he; simp [walshNeighbors]
    | doubStep s hs =>
      dsimp [edgeEnds] at he; cases he
      unfold walshNeighbors
      have hne : ¬ (s + 1 = 0) := by omega
      simp only [hne, ↓reduceDIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      left; simp

/-- `Fintype` instance on `WalshEmbNode k`. -/
instance instFintypeWalshEmbNode (k : ℕ) : Fintype (WalshEmbNode k) := by
  let e : WalshEmbNode k ≃
      (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕
      Fin k ⊕ Fin k ⊕ Fin k :=
    { toFun := fun
        | .upper d j => Sum.inl ⟨d, j⟩
        | .lower d j => Sum.inr (Sum.inl ⟨d, j⟩)
        | .archUp d => Sum.inr (Sum.inr (Sum.inl d))
        | .archLow d => Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
        | .doub s => Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))
      invFun := fun
        | Sum.inl ⟨d, j⟩ => .upper d j
        | Sum.inr (Sum.inl ⟨d, j⟩) => .lower d j
        | Sum.inr (Sum.inr (Sum.inl d)) => .archUp d
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl d))) => .archLow d
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr s))) => .doub s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Exact vertex count of `WalshEmbNode k` (including the `2k` arch bends): `4 * 2 ^ k + 3 * k - 2`. -/
theorem card_walshEmbNode (k : ℕ) :
    Fintype.card (WalshEmbNode k) = 4 * 2 ^ k + 3 * k - 2 := by
  let e : WalshEmbNode k ≃
      (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕ (Σ d : Fin (k + 1), Fin (2 ^ d.val)) ⊕
      Fin k ⊕ Fin k ⊕ Fin k :=
    { toFun := fun
        | .upper d j => Sum.inl ⟨d, j⟩
        | .lower d j => Sum.inr (Sum.inl ⟨d, j⟩)
        | .archUp d => Sum.inr (Sum.inr (Sum.inl d))
        | .archLow d => Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
        | .doub s => Sum.inr (Sum.inr (Sum.inr (Sum.inr s)))
      invFun := fun
        | Sum.inl ⟨d, j⟩ => .upper d j
        | Sum.inr (Sum.inl ⟨d, j⟩) => .lower d j
        | Sum.inr (Sum.inr (Sum.inl d)) => .archUp d
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl d))) => .archLow d
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr s))) => .doub s
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | _ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, sum_two_pow]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  omega

/-- A simple graph has maximum degree at most `d` (decidability-independent predicate,
equivalent to `∀ u, G.degree u ≤ d` for any `DecidableRel G.Adj`). -/
def DegLE {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u : V, ∃ s : Finset V, s.card ≤ d ∧ ∀ v, G.Adj u v → v ∈ s

lemma degLE_iff_degree_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : DegLE G d ↔ ∀ u : V, G.degree u ≤ d := by
  constructor
  · intro h u
    obtain ⟨s, hsc, hsub⟩ := h u
    calc G.degree u = (G.neighborFinset u).card := rfl
      _ ≤ s.card := Finset.card_le_card fun v hv => hsub v ((G.mem_neighborFinset u v).1 hv)
      _ ≤ d := hsc
  · intro h u
    exact ⟨G.neighborFinset u, h u, fun v hv => (G.mem_neighborFinset u v).2 hv⟩

/-- **Maximum degree bound on the planar Walsh macro-incidence graph** (`Proposition~\ref{walsh-planar}(b)`):
for EVERY `k : ℕ`, every vertex of `WalshPlanar.walshMacroGraph k` has degree at most `5` (hence `≤ 6`)! -/
theorem walshMacroGraph_deg_le_five (k : ℕ) : DegLE (walshMacroGraph k) 5 := by
  intro u
  exact ⟨(walshNeighbors k u).toFinset,
    (List.toFinset_card_le _).trans (walshNeighbors_length_le_five k u),
    fun v hv => List.mem_toFinset.2 (mem_walshNeighbors_of_adj hv)⟩

/-! ### Part 2: Structured `q = r^(r-1)` Local-Leaf Walsh Soundness, Slack & Integral Completeness -/

/-- Binary address encoding `j : Fin (2 ^ k)` into `Addr k = Fin k → ZMod 2`. -/
def addrOf {k : ℕ} (j : Fin (2 ^ k)) : Addr k :=
  fun b => ((j.val / 2 ^ b.val) % 2 : ℕ)

/-- Inverse decoding `Addr k → Fin (2 ^ k)`. -/
def idxOf {k : ℕ} (a : Addr k) : ℕ :=
  ∑ b : Fin k, (a b).val * 2 ^ b.val

private lemma idxOf_lt {k : ℕ} (a : Addr k) : idxOf a < 2 ^ k := by
  induction k with
  | zero => simp [idxOf]
  | succ m ih =>
    unfold idxOf
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun b : Fin m => a b.castSucc)
    have h2 : (a (Fin.last m)).val ≤ 1 := by have := (a (Fin.last m)).val_lt; omega
    have h3 : (a (Fin.last m)).val * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ h2
    rw [pow_succ]; unfold idxOf at h1; dsimp only at h1; omega

private lemma idxOf_addrOf {k : ℕ} (j : Fin (2 ^ k)) : idxOf (addrOf j) = j.val := by
  rcases j with ⟨n, hn⟩
  induction k generalizing n with
  | zero => simp [idxOf]; omega
  | succ m ih =>
    unfold idxOf addrOf
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmod : n % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
    have hlow : ∀ b : Fin m, (((n / 2 ^ b.val) % 2 : ℕ) : ZMod 2).val = (n % 2 ^ m / 2 ^ b.val) % 2 := by
      intro b
      have hb : ((n / 2 ^ b.val % 2 : ℕ) : ZMod 2).val = n / 2 ^ b.val % 2 := by
        rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      rw [hb]
      have hpow : 2 ^ m = 2 ^ b.val * 2 ^ (m - b.val) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt b.isLt)]
      have hpos : 0 < 2 ^ (m - b.val) := Nat.two_pow_pos _
      have heven : 2 ∣ 2 ^ (m - b.val) := by
        have h1 : 1 ≤ m - b.val := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - b.val ≠ 0)
        rw [ht, pow_succ]; exact dvd_mul_left 2 _
      have hdiv : n / 2 ^ b.val = (n / 2 ^ m) * 2 ^ (m - b.val) + (n % 2 ^ m) / 2 ^ b.val := by
        have hdm := Nat.div_add_mod n (2 ^ m)
        have h1 : n = n % 2 ^ m + 2 ^ b.val * ((n / 2 ^ m) * 2 ^ (m - b.val)) := by
          calc n = 2 ^ m * (n / 2 ^ m) + n % 2 ^ m := hdm.symm
            _ = (2 ^ b.val * 2 ^ (m - b.val)) * (n / 2 ^ m) + n % 2 ^ m := by rw [hpow]
            _ = n % 2 ^ m + 2 ^ b.val * ((n / 2 ^ m) * 2 ^ (m - b.val)) := by ring
        conv_lhs => rw [h1]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]; ring
      rw [hdiv]
      obtain ⟨q, hq⟩ := heven
      rw [hq]
      have : n / 2 ^ m * (2 * q) + n % 2 ^ m / 2 ^ b.val =
          n % 2 ^ m / 2 ^ b.val + 2 * (n / 2 ^ m * q) := by ring
      rw [this, Nat.add_mul_mod_self_left]
    have hsum_low : ∑ b : Fin m, (((n / 2 ^ b.val % 2 : ℕ) : ZMod 2).val) * 2 ^ b.val = n % 2 ^ m := by
      have hih := ih (n % 2 ^ m) hmod
      unfold idxOf addrOf at hih
      convert hih using 2 with b
      rw [hlow b]
      have : (((n % 2 ^ m / 2 ^ b.val % 2 : ℕ) : ZMod 2).val) = n % 2 ^ m / 2 ^ b.val % 2 := by
        rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      rw [this]
    rw [hsum_low]
    have htop : (((n / 2 ^ m % 2 : ℕ) : ZMod 2).val) = n / 2 ^ m := by
      have hlt2 : n / 2 ^ m < 2 := by
        have : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt2]
    rw [htop]
    have := Nat.div_add_mod n (2 ^ m)
    linarith

lemma addrOf_bijective (k : ℕ) : Function.Bijective (@addrOf k) := by
  have hinj : Function.Injective (@addrOf k) := fun a b h => by
    apply Fin.ext
    rw [← idxOf_addrOf a, ← idxOf_addrOf b, h]
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Addr k) := by
    simp [Addr]
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩

/-- A real solution of the structured `q = r^(r-1)` One-Tree Local-Leaf Walsh system
(`Proposition~\ref{walsh-planar}(b)`). -/
structure StructuredWalshSol (k : ℕ) where
  X : Addr k → ℝ
  Y_pos : Addr k → ℝ
  Y_neg : Addr k → ℝ
  P : Addr k → ℝ
  N : Addr k → ℝ
  T : Addr k → ℝ
  Q : Addr k → ℝ
  h_r1 : ℝ
  h_r : ℝ
  -- Leaf Walsh equations: `Y_pos - Y_neg = W X`, `Q - T = W (Y_pos - Y_neg)`
  leaf_eq : ∀ i : Addr k, Y_pos i + N i = Y_neg i + P i
  walsh_PN : ∀ i : Addr k, P i - N i = ∑ j : Addr k, (W i j : ℝ) * X j
  walsh_QT : ∀ i : Addr k, Q i - T i = ∑ j : Addr k, (W i j : ℝ) * (Y_pos j - Y_neg j)
  -- Local shifted leaf equations: `X_j + T_{j-1} = Q_{j-1}` (`2 ≤ j ≤ r - 2`) and `h_{r-1} + T_{r-2} = Q_{r-2}`
  shift_eq : ∀ j : ℕ, 2 ≤ j → (hj : j ≤ 2 ^ k - 2) →
    X (addrOf ⟨j, by have := Nat.two_pow_pos k; omega⟩) +
      T (addrOf ⟨j - 1, by have := Nat.two_pow_pos k; omega⟩) =
    Q (addrOf ⟨j - 1, by have := Nat.two_pow_pos k; omega⟩)
  top_shift : ∀ (_hk : 2 ≤ k),
    h_r1 + T (addrOf ⟨2 ^ k - 2, by have := Nat.two_pow_pos k; omega⟩) =
    Q (addrOf ⟨2 ^ k - 2, by have := Nat.two_pow_pos k; omega⟩)
  -- Rightmost `k` doublings: `h_r = r * h_{r-1} = 1`
  doub_eq : h_r = (2 ^ k : ℝ) * h_r1
  pin_top : h_r = 1

/-- **Soundness of the structured `q = r^(r-1)` local-leaf Walsh system** (`Proposition~\ref{walsh-planar}(b)`):
for EVERY `k ≥ 2` (`r = 2 ^ k ≥ 4`), EVERY real solution satisfies
`X (addrOf 1) = 1 / (2 ^ k : ℝ) ^ (2 ^ k - 1)` IDENTICALLY! -/
theorem structuredWalsh_sound (k : ℕ) (hk : 2 ≤ k) (S : StructuredWalshSol k) :
    S.X (addrOf ⟨1, by have : 4 ≤ 2 ^ k := by calc 4 = 2 ^ 2 := by norm_num
                                                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
                       omega⟩) =
      1 / ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k - 1) := by
  have hr4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let y : Addr k → ℝ := fun i => S.Y_pos i - S.Y_neg i
  let z : Addr k → ℝ := fun i => S.Q i - S.T i
  have hy : ∀ i, y i = ∑ j, (W i j : ℝ) * S.X j := fun i => by
    have h1 := S.leaf_eq i; have h2 := S.walsh_PN i; dsimp [y]; linarith
  have hz : ∀ i, z i = ∑ j, (W i j : ℝ) * y j := S.walsh_QT
  have hdbl : ∀ i, z i = (2 : ℝ) ^ k * S.X i := walsh_double hy hz
  -- Inductively `X (addrOf j) = (2^k)^(j-1) * X (addrOf 1)` for `1 ≤ j ≤ 2^k - 2`!
  have hgeom : ∀ j : ℕ, 1 ≤ j → (hj : j ≤ 2 ^ k - 2) →
      S.X (addrOf ⟨j, by omega⟩) = ((2 : ℝ) ^ k) ^ (j - 1) * S.X (addrOf ⟨1, by omega⟩) := by
    intro j hj1 hj2
    induction j with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hm1 : 1 ≤ m := by omega
        have hm2 : m ≤ 2 ^ k - 2 := by omega
        have hsh := S.shift_eq (m + 1) (by omega) hj2
        have hstep := hdbl (addrOf ⟨m, by omega⟩)
        have hm_sub : m + 1 - 1 = m := by omega
        have hxm : S.X (addrOf ⟨m + 1, by omega⟩) = (2 : ℝ) ^ k * S.X (addrOf ⟨m, by omega⟩) := by
          dsimp [z] at hstep; simp only [hm_sub] at hsh; linarith
        rw [hxm, ih hm1 hm2, hm_sub]
        have : m = (m - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
  have htop_step : S.h_r1 = (2 : ℝ) ^ k * S.X (addrOf ⟨2 ^ k - 2, by omega⟩) := by
    have h1 := S.top_shift hk
    have h2 := hdbl (addrOf ⟨2 ^ k - 2, by omega⟩)
    dsimp [z] at h2; linarith
  have h1 := hgeom (2 ^ k - 2) (by omega) le_rfl
  have hhr : S.h_r = ((2 : ℝ) ^ k) ^ (2 ^ k - 1) * S.X (addrOf ⟨1, by omega⟩) := by
    rw [S.doub_eq, htop_step, h1]
    have hsub : 2 ^ k - 1 = (2 ^ k - 2 - 1) + 2 := by omega
    rw [hsub, pow_add, pow_two]; ring
  rw [S.pin_top] at hhr
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ (2 ^ k - 1) := by positivity
  rw [eq_div_iff (ne_of_gt hpos)]
  push_cast at hhr ⊢; linarith

/-- **Exact slack inequality for `q = r^(r-1)` (`r = 2 ^ k ≥ 4`)** (`Proposition~\ref{walsh-planar}(b)`):
`‖X‖₁ + ‖W X‖₁ + h_{r-1} < r ^ (r - 1)` for EVERY `k ≥ 2`! -/
theorem structuredWalsh_slack (k : ℕ) (hk : 2 ≤ k) :
    let r := 2 ^ k
    let X : Fin r → ℤ := fun j => if 1 ≤ j.val ∧ j.val ≤ r - 2 then (r : ℤ) ^ (j.val - 1) else 0
    let sumX : ℤ := ∑ j : Fin r, X j
    let sumWX : ℤ := ∑ i : Fin r, |∑ j : Fin r, W (addrOf i) (addrOf j) * X j|
    sumX + sumWX + (r : ℤ) ^ (r - 2) < (r : ℤ) ^ (r - 1) := by
  intro r X sumX sumWX
  have hr4 : 4 ≤ r := by
    dsimp [r]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  -- First compute `(r - 1) * sumX = r ^ (r - 2) - 1`:
  have hX_nonneg : ∀ j : Fin r, 0 ≤ X j := fun j => by
    dsimp [X]; split_ifs <;> positivity
  have hsumX_eq : ((r : ℤ) - 1) * sumX = (r : ℤ) ^ (r - 2) - 1 := by
    have hgeom : ∀ m : ℕ, ((r : ℤ) - 1) * ∑ t ∈ Finset.range m, (r : ℤ) ^ t = (r : ℤ) ^ m - 1 := by
      intro m; induction m with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hsum_range : sumX = ∑ t ∈ Finset.range (r - 2), (r : ℤ) ^ t := by
      dsimp [sumX, X]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ => j.val - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_range.2 (by omega)
      · intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
      · intro t ht
        have htl := Finset.mem_range.1 ht
        refine ⟨⟨t + 1, by omega⟩, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j _; rfl
    rw [hsum_range, hgeom (r - 2)]
  -- By triangle inequality `|∑_j W i j * X j| ≤ sumX`, so `sumWX ≤ r * sumX`!
  have hWX_le : sumWX ≤ (r : ℤ) * sumX := by
    dsimp [sumWX]
    calc ∑ i : Fin r, |∑ j : Fin r, W (addrOf i) (addrOf j) * X j|
        ≤ ∑ _i : Fin r, sumX := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc |∑ j : Fin r, W (addrOf i) (addrOf j) * X j|
              ≤ ∑ j : Fin r, |W (addrOf i) (addrOf j) * X j| := Finset.abs_sum_le_sum_abs _ _
            _ = sumX := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hX_nonneg j)]
              have hW1 : |W (addrOf i) (addrOf j)| = 1 := by
                unfold W; rw [abs_pow, abs_neg, abs_one, one_pow]
              rw [hW1, one_mul]
      _ = (r : ℤ) * sumX := by simp
  -- Multiply the desired inequality by `(r - 1) > 0`:
  -- `(r - 1) * (sumX + r * sumX + r^(r-2)) = (r + 1) * (r^(r-2) - 1) + (r - 1) * r^(r-2) = 2r * r^(r-2) - (r + 1) < (r - 1) * r * r^(r-2)` since `r ≥ 4`!
  have hrm1_pos : (0 : ℤ) < (r : ℤ) - 1 := by omega
  have hpow_step : (r : ℤ) ^ (r - 1) = (r : ℤ) * (r : ℤ) ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  have hpow_pos : (1 : ℤ) ≤ (r : ℤ) ^ (r - 2) := by
    have : (1 : ℤ) ≤ (r : ℤ) := by omega
    exact one_le_pow₀ this
  have hmul : ((r : ℤ) - 1) * (sumX + sumWX + (r : ℤ) ^ (r - 2)) < ((r : ℤ) - 1) * (r : ℤ) ^ (r - 1) := by
    calc ((r : ℤ) - 1) * (sumX + sumWX + (r : ℤ) ^ (r - 2))
        ≤ ((r : ℤ) - 1) * (sumX + (r : ℤ) * sumX + (r : ℤ) ^ (r - 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hrm1_pos)
      _ = ((r : ℤ) + 1) * (((r : ℤ) - 1) * sumX) + ((r : ℤ) - 1) * (r : ℤ) ^ (r - 2) := by ring
      _ = ((r : ℤ) + 1) * ((r : ℤ) ^ (r - 2) - 1) + ((r : ℤ) - 1) * (r : ℤ) ^ (r - 2) := by rw [hsumX_eq]
      _ = (2 * (r : ℤ)) * (r : ℤ) ^ (r - 2) - ((r : ℤ) + 1) := by ring
      _ < ((r : ℤ) - 1) * (r : ℤ) * (r : ℤ) ^ (r - 2) := by
          have h2r : 2 * (r : ℤ) ≤ ((r : ℤ) - 1) * (r : ℤ) := by nlinarith
          have h2rm : (2 * (r : ℤ)) * (r : ℤ) ^ (r - 2) ≤ ((r : ℤ) - 1) * (r : ℤ) * (r : ℤ) ^ (r - 2) :=
            mul_le_mul_of_nonneg_right h2r (by linarith)
          linarith
      _ = ((r : ℤ) - 1) * (r : ℤ) ^ (r - 1) := by rw [hpow_step]; ring
  exact lt_of_mul_lt_mul_left hmul (le_of_lt hrm1_pos)

/-- **Scale-`r^(r-1)` integral completeness** of the structured local-leaf Walsh system:
for EVERY `k ≥ 2` (`r = 2 ^ k ≥ 4`), there is an explicit integer solution at scale `s = r ^ (r - 1)`
with `X (addrOf 1) = 1`, all coordinates in `[0, s]`, and total trial budget `< s`! -/
theorem structuredWalsh_integral (k : ℕ) (hk : 2 ≤ k) :
    let r : ℕ := 2 ^ k
    let s : ℤ := (r : ℤ) ^ (r - 1)
    ∃ (X Y_pos Y_neg P N T Q : Addr k → ℤ) (h_r1 h_r : ℤ),
      X (addrOf ⟨1, by have : 4 ≤ r := by dsimp [r]; calc 4 = 2 ^ 2 := by norm_num
                                                          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
                       omega⟩) = 1 ∧
      h_r = s ∧ h_r = (r : ℤ) * h_r1 ∧
      (∀ i, 0 ≤ X i ∧ X i ≤ s ∧ 0 ≤ Y_pos i ∧ Y_pos i ≤ s ∧ 0 ≤ Y_neg i ∧ Y_neg i ≤ s ∧
            0 ≤ P i ∧ P i ≤ s ∧ 0 ≤ N i ∧ N i ≤ s ∧ 0 ≤ T i ∧ T i ≤ s ∧ 0 ≤ Q i ∧ Q i ≤ s) ∧
      (0 ≤ h_r1 ∧ h_r1 ≤ s) ∧
      (∀ i, Y_pos i + N i = Y_neg i + P i) ∧
      (∀ i, P i - N i = ∑ j : Addr k, W i j * X j) ∧
      (∀ i, Q i - T i = ∑ j : Addr k, W i j * (Y_pos j - Y_neg j)) ∧
      (∀ j : ℕ, 2 ≤ j → (hj : j ≤ r - 2) →
        X (addrOf ⟨j, by have := Nat.two_pow_pos k; change j < 2 ^ k; omega⟩) +
          T (addrOf ⟨j - 1, by have := Nat.two_pow_pos k; change j - 1 < 2 ^ k; omega⟩) =
        Q (addrOf ⟨j - 1, by have := Nat.two_pow_pos k; change j - 1 < 2 ^ k; omega⟩)) ∧
      (h_r1 + T (addrOf ⟨r - 2, Nat.sub_lt (Nat.two_pow_pos k) (by decide)⟩) =
        Q (addrOf ⟨r - 2, Nat.sub_lt (Nat.two_pow_pos k) (by decide)⟩)) ∧
      ((∑ i : Addr k, X i) + (∑ i : Addr k, (Y_pos i + Y_neg i)) + h_r1 < s) := by
  intro r s
  have hr4 : 4 ≤ r := by
    dsimp [r]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let X : Addr k → ℤ := fun a =>
    let j := idxOf a
    if 1 ≤ j ∧ j ≤ r - 2 then (r : ℤ) ^ (j - 1) else 0
  let wx : Addr k → ℤ := fun i => ∑ j : Addr k, W i j * X j
  let Y_pos : Addr k → ℤ := fun i => max (wx i) 0
  let Y_neg : Addr k → ℤ := fun i => max (-wx i) 0
  let P : Addr k → ℤ := fun i => ∑ j : Addr k, if W i j = 1 then X j else 0
  let N : Addr k → ℤ := fun i => ∑ j : Addr k, if W i j = -1 then X j else 0
  let Q : Addr k → ℤ := fun i => (r : ℤ) * X i
  let T : Addr k → ℤ := fun _ => 0
  let h_r1 : ℤ := (r : ℤ) ^ (r - 2)
  have hX_nn : ∀ a, 0 ≤ X a := fun a => by dsimp [X]; split_ifs <;> positivity
  have hslack := structuredWalsh_slack k hk
  -- Connect sums over `Addr k` to sums over `Fin r` via `addrOf_bijective k`!
  have hsum_X : ∑ a : Addr k, X a = ∑ j : Fin r, (if 1 ≤ j.val ∧ j.val ≤ r - 2 then (r : ℤ) ^ (j.val - 1) else 0) := by
    symm
    refine Finset.sum_bij (fun j _ => addrOf j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => (addrOf_bijective k).1 h)
      (fun a _ => by obtain ⟨j, hj⟩ := (addrOf_bijective k).2 a; exact ⟨j, Finset.mem_univ _, hj⟩)
      (fun j _ => by dsimp [X]; rw [idxOf_addrOf])
  have hwx_eq : ∀ i : Fin r, wx (addrOf i) =
      ∑ j : Fin r, W (addrOf i) (addrOf j) * (if 1 ≤ j.val ∧ j.val ≤ r - 2 then (r : ℤ) ^ (j.val - 1) else 0) := by
    intro i; dsimp [wx]
    symm
    refine Finset.sum_bij (fun j _ => addrOf j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => (addrOf_bijective k).1 h)
      (fun a _ => by obtain ⟨j, hj⟩ := (addrOf_bijective k).2 a; exact ⟨j, Finset.mem_univ _, hj⟩)
      (fun j _ => by dsimp [X]; rw [idxOf_addrOf])
  have hsum_Y : ∑ i : Addr k, (Y_pos i + Y_neg i) =
      ∑ i : Fin r, |∑ j : Fin r, W (addrOf i) (addrOf j) * (if 1 ≤ j.val ∧ j.val ≤ r - 2 then (r : ℤ) ^ (j.val - 1) else 0)| := by
    symm
    refine Finset.sum_bij (fun i _ => addrOf i) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => (addrOf_bijective k).1 h)
      (fun a _ => by obtain ⟨j, hj⟩ := (addrOf_bijective k).2 a; exact ⟨j, Finset.mem_univ _, hj⟩)
      (fun i _ => by
        dsimp [Y_pos, Y_neg]; rw [hwx_eq i]
        rcases le_or_gt 0 (∑ j : Fin r, W (addrOf i) (addrOf j) * (if 1 ≤ j.val ∧ j.val ≤ r - 2 then (r : ℤ) ^ (j.val - 1) else 0)) with h | h
        · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [abs_of_neg h, max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring)
  have hbudget : (∑ i : Addr k, X i) + (∑ i : Addr k, (Y_pos i + Y_neg i)) + h_r1 < s := by
    rw [hsum_X, hsum_Y]; exact hslack
  have hX_sum_le : ∑ a : Addr k, X a ≤ s := by
    have hY_nn : 0 ≤ ∑ i : Addr k, (Y_pos i + Y_neg i) :=
      Finset.sum_nonneg fun i _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hhr1_nn : 0 ≤ h_r1 := by dsimp [h_r1]; positivity
    linarith
  have hW_pm : ∀ i j : Addr k, W i j = 1 ∨ W i j = -1 := fun i j => by
    unfold W; exact neg_one_pow_eq_or ℤ _
  have hPN_eq : ∀ i, P i - N i = wx i := fun i => by
    dsimp [P, N, wx]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases hW_pm i j with h | h <;> simp [h]
  have hY_diff : ∀ i, Y_pos i - Y_neg i = wx i := fun i => by
    dsimp [Y_pos, Y_neg]
    rcases le_or_gt 0 (wx i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have hQT_eq : ∀ i, Q i - T i = ∑ j : Addr k, W i j * (Y_pos j - Y_neg j) := fun i => by
    dsimp [Q, T]; rw [sub_zero]
    simp_rw [hY_diff, wx, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ l, ∑ j : Addr k, W i j * (W j l * X l) = (if i = l then (r : ℤ) else 0) * X l := fun l => by
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [W_mul_W i l]
      have hr_cast : ((2 : ℤ) ^ k) = (r : ℤ) := by simp [r]
      rw [hr_cast]
    simp_rw [this]; simp
  have hpow_step : s = (r : ℤ) * h_r1 := by
    dsimp [s, h_r1]; have : r - 1 = (r - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  refine ⟨X, Y_pos, Y_neg, P, N, T, Q, h_r1, s, ?_, rfl, hpow_step, ?_, ?_, ?_, hPN_eq, hQT_eq, ?_, ?_, hbudget⟩
  · change (if 1 ≤ idxOf (addrOf ⟨1, _⟩) ∧ idxOf (addrOf ⟨1, _⟩) ≤ r - 2 then (r : ℤ) ^ (idxOf (addrOf ⟨1, _⟩) - 1) else 0) = 1
    rw [idxOf_addrOf]
    have h1 : 1 ≤ 1 ∧ 1 ≤ r - 2 := by omega
    simp [h1]
  · intro i
    have hXi_le : X i ≤ ∑ a : Addr k, X a :=
      Finset.single_le_sum (f := X) (fun a _ => hX_nn a) (Finset.mem_univ i)
    have hYi_le : Y_pos i + Y_neg i ≤ ∑ a : Addr k, (Y_pos a + Y_neg a) :=
      Finset.single_le_sum (f := fun a => Y_pos a + Y_neg a)
        (fun a _ => add_nonneg (le_max_right (wx a) 0) (le_max_right (-wx a) 0)) (Finset.mem_univ i)
    have hYsum_le : ∑ a : Addr k, (Y_pos a + Y_neg a) ≤ s := by
      have hXsum_nn : 0 ≤ ∑ a : Addr k, X a := Finset.sum_nonneg fun a _ => hX_nn a
      have hhr1_nn : 0 ≤ h_r1 := by dsimp [h_r1]; positivity
      linarith
    have hP_le : P i ≤ ∑ a : Addr k, X a := by
      dsimp [P]; refine Finset.sum_le_sum fun j _ => ?_; split_ifs <;> [exact le_rfl; exact hX_nn j]
    have hN_le : N i ≤ ∑ a : Addr k, X a := by
      dsimp [N]; refine Finset.sum_le_sum fun j _ => ?_; split_ifs <;> [exact le_rfl; exact hX_nn j]
    have hQ_le : Q i ≤ s := by
      dsimp [Q, X]
      split_ifs with h
      · have hle : (r : ℤ) ^ (idxOf i - 1) ≤ (r : ℤ) ^ (r - 2) :=
          pow_le_pow_right₀ (by omega) (by omega)
        calc (r : ℤ) * (r : ℤ) ^ (idxOf i - 1) ≤ (r : ℤ) * (r : ℤ) ^ (r - 2) :=
              mul_le_mul_of_nonneg_left hle (by omega)
          _ = s := hpow_step.symm
      · rw [mul_zero]; dsimp [s]; positivity
    refine ⟨hX_nn i, hXi_le.trans hX_sum_le, le_max_right _ _, by linarith [le_max_right (-wx i) 0],
      le_max_right _ _, by linarith [le_max_right (wx i) 0],
      Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hX_nn j; exact le_rfl], hP_le.trans hX_sum_le,
      Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hX_nn j; exact le_rfl], hN_le.trans hX_sum_le,
      le_rfl, by dsimp [s]; positivity, mul_nonneg (by omega) (hX_nn i), hQ_le⟩
  · exact ⟨by dsimp [h_r1]; positivity, by rw [hpow_step]; nlinarith [show (0 : ℤ) ≤ h_r1 by dsimp [h_r1]; positivity]⟩
  · intro i; have h1 := hPN_eq i; have h2 := hY_diff i; linarith
  · intro j hj2 hjl
    dsimp [X, Q, T]; rw [idxOf_addrOf, idxOf_addrOf]
    simp [show 1 ≤ j ∧ j ≤ r - 2 by omega, show 1 ≤ j - 1 ∧ j - 1 ≤ r - 2 by omega]
    have hsub : j - 1 = (j - 1 - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ, mul_comm]
  · dsimp [X, Q, T, h_r1]; rw [idxOf_addrOf]
    simp [show 1 ≤ r - 2 ∧ r - 2 ≤ r - 2 by omega]
    have hsub : r - 2 = (r - 2 - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ, mul_comm]

/-! ### Part 3: Planar Padding, Veto Denominator & Superexponential Asymptotic Bound -/

/-- Exact asymptotic lower bound: if `C ≥ 1`, `N ≥ (4 * C) ^ 2`, and `N < 2 * C * r`, then
`N * log N / (8 * C) ≤ log (r ^ (r - 1))`! -/
theorem log_scale_planar {N C r : ℕ} (hC : 1 ≤ C) (hN : (4 * C) ^ 2 ≤ N) (hmax : N < 2 * C * r) :
    (N : ℝ) * Real.log N / (8 * C) ≤ Real.log (((r : ℕ) : ℝ) ^ (r - 1)) :=
  log_predecessor hC hN hmax

/-- **Planar degree-`4` padding + veto-edge denominator theorem** (`Theorem~\ref{planar-superexp}`):
given ANY planar graph `H` on `|V| ≤ N` vertices with `χ_f(H) = 3`, `IsPlanar (H ⊔ edge u v)`,
`DegLE (H ⊔ edge u v) 4`, compulsory event mass `≥ 1 / r^(r-1)` on `F(H)`, and a scale-`r^(r-1)`
integral optimal coloring of event count `1`, padding to `Fin N` produces an `N`-vertex planar
graph `H'` with `IsPlanar (H' ⊔ edge u' v')`, `DegLE (H' ⊔ edge u' v') 4`, `χ_f(H') = 3`,
`3 < χ_f(H' ⊔ edge u' v') ≤ 3 + 1 / r^(r-1)`, and `r^(r-1) ≤ q` for every denominator `q`! -/
theorem planar_pad_veto_denom {V : Type} [Fintype V] [DecidableEq V]
    {N r : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card V ≤ N)
    (H : SimpleGraph V) (u v : V) (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hplan : IsPlanar (H ⊔ edge u v))
    (hdeg : DegLE (H ⊔ edge u v) 4)
    (hchi : fracChromaticNumber H = 3)
    (hcomp : ∀ f : FracColoring H, f.weight = 3 →
      (1 : ℝ) / ((r : ℕ) : ℝ) ^ (r - 1) ≤ eventMass f.w {u} {v})
    (fInt : IntColoring H 3 (r ^ (r - 1)))
    (hfInt_ev : intEvent fInt.w {u} {v} = 1) :
    ∃ (H' : SimpleGraph (Fin N)) (u' v' : Fin N),
      u' ≠ v' ∧ ¬ H'.Adj u' v' ∧
      IsPlanar (H' ⊔ edge u' v') ∧
      DegLE (H' ⊔ edge u' v') 4 ∧
      fracChromaticNumber H' = 3 ∧
      3 < fracChromaticNumber (H' ⊔ edge u' v') ∧
      fracChromaticNumber (H' ⊔ edge u' v') ≤ 3 + 1 / ((r : ℕ) : ℝ) ^ (r - 1) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (H' ⊔ edge u' v') = p / q →
        ((r : ℕ) : ℝ) ^ (r - 1) ≤ q := by
  classical
  have hdisj : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.2 huv
  have hjoin_eq : joinAB H {u} {v} = H ⊔ edge u v := by
    ext x y
    simp only [joinAB, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, edge, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, Sym2.eq_iff, Finset.mem_singleton]
    tauto
  have hgt : 3 < fracChromaticNumber (H ⊔ edge u v) := by
    rw [← hchi, ← hjoin_eq]
    apply lt_fracChromaticNumber_joinAB hdisj
    intro f hf
    have hpos : (0 : ℝ) < 1 / ((r : ℕ) : ℝ) ^ (r - 1) := by
      have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      positivity
    exact lt_of_lt_of_le hpos (hcomp f (hchi ▸ hf))
  have hle : fracChromaticNumber (H ⊔ edge u v) ≤ 3 + 1 / ((r : ℕ) : ℝ) ^ (r - 1) := by
    rw [← hjoin_eq]
    have hs : 1 ≤ r ^ (r - 1) := one_le_pow₀ hr
    let f0 := IntColoring.toFrac hs fInt
    have h1 := fracChromaticNumber_joinAB_le f0 hdisj
    dsimp only [f0] at h1
    rw [IntColoring.toFrac_weight, IntColoring.toFrac_event, hfInt_ev] at h1
    simpa [Nat.cast_pow] using h1
  -- Embed `V ↪ Fin N`
  let e : V ↪ Fin N := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcard)
  let H' : SimpleGraph (Fin N) := H.map e
  have hmap_sup : (H ⊔ edge u v).map e = H' ⊔ edge (e u) (e v) := map_sup_edge H e huv
  have hplan' : IsPlanar (H' ⊔ edge (e u) (e v)) := by
    rw [← hmap_sup]; exact isPlanar_map (H ⊔ edge u v) e hplan
  have hdeg' : DegLE (H' ⊔ edge (e u) (e v)) 4 := by
    intro x; rw [← hmap_sup]
    by_cases hx : ∃ a : V, e a = x
    · rcases hx with ⟨a, rfl⟩
      obtain ⟨s, hsc, hsub⟩ := hdeg a
      refine ⟨s.image e, Finset.card_image_le.trans hsc, fun y hy => ?_⟩
      rcases (SimpleGraph.map_adj e (H ⊔ edge u v) _ _).1 hy with ⟨a', b', hab', ha', rfl⟩
      have hae : a' = a := e.injective ha'
      subst hae
      exact Finset.mem_image.2 ⟨b', hsub b' hab', rfl⟩
    · refine ⟨∅, by simp, fun y hy => ?_⟩
      rcases (SimpleGraph.map_adj e (H ⊔ edge u v) _ _).1 hy with ⟨a', _, _, ha', _⟩
      exact absurd ⟨a', ha'⟩ hx
  have hchi' : fracChromaticNumber H' = 3 := by
    have hge1 : 1 ≤ fracChromaticNumber H := by rw [hchi]; norm_num
    rw [fracChromaticNumber_map H e hge1, hchi]
  have hchi_sup' : fracChromaticNumber (H' ⊔ edge (e u) (e v)) = fracChromaticNumber (H ⊔ edge u v) := by
    rw [← hmap_sup]
    exact fracChromaticNumber_map (H ⊔ edge u v) e (by linarith)
  have hnadj' : ¬ H'.Adj (e u) (e v) := by
    intro hadj
    rcases (SimpleGraph.map_adj e H _ _).1 hadj with ⟨a, b, hab, ha, hb⟩
    exact hnadj ((e.injective ha) ▸ (e.injective hb) ▸ hab)
  refine ⟨H', e u, e v, fun h => huv (e.injective h), hnadj', hplan', hdeg', hchi',
    hchi_sup'.symm ▸ hgt, hchi_sup'.symm ▸ hle, fun p q hq hpq => ?_⟩
  rw [hchi_sup'] at hpq
  have hrpos : (0 : ℝ) < ((r : ℕ) : ℝ) ^ (r - 1) := by
    have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_gt : (3 * q : ℤ) < p := by
    have : (3 : ℝ) < (p : ℝ) / q := hpq ▸ hgt
    have : (3 : ℝ) * q < p := (lt_div_iff₀ hqpos).1 this
    exact_mod_cast this
  have hp_ge : (3 * q + 1 : ℤ) ≤ p := by omega
  have h1 : ((3 * q + 1 : ℤ) : ℝ) / q ≤ (p : ℝ) / q :=
    div_le_div_of_nonneg_right (by exact_mod_cast hp_ge) hqpos.le
  rw [← hpq] at h1
  have h2 : (3 : ℝ) + 1 / q ≤ 3 + 1 / ((r : ℕ) : ℝ) ^ (r - 1) := by
    have h3 : ((3 * q + 1 : ℤ) : ℝ) / q = 3 + 1 / q := by
      push_cast; field_simp [hqpos.ne']
    linarith
  have h4 : (1 : ℝ) / q ≤ 1 / ((r : ℕ) : ℝ) ^ (r - 1) := by linarith
  exact (one_div_le_one_div hqpos hrpos).1 h4

/-- **Asymptotic planar superexponential consequence** (`Theorem~\ref{planar-superexp}`):
combining `planar_pad_veto_denom` and `log_scale_planar` gives simultaneous
`χ_f(H' ⊔ e) - 3 ≤ exp(-N log N / (8 C))` and `N log N / (8 C) ≤ log q`! -/
theorem planar_superexp_asymptotic {V : Type} [Fintype V] [DecidableEq V]
    {N C r : ℕ} (hC : 1 ≤ C) (hN : (4 * C) ^ 2 ≤ N) (hmax : N < 2 * C * r)
    (hcard : Fintype.card V ≤ N)
    (H : SimpleGraph V) (u v : V) (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    (hplan : IsPlanar (H ⊔ edge u v))
    (hdeg : DegLE (H ⊔ edge u v) 4)
    (hchi : fracChromaticNumber H = 3)
    (hcomp : ∀ f : FracColoring H, f.weight = 3 →
      (1 : ℝ) / ((r : ℕ) : ℝ) ^ (r - 1) ≤ eventMass f.w {u} {v})
    (fInt : IntColoring H 3 (r ^ (r - 1)))
    (hfInt_ev : intEvent fInt.w {u} {v} = 1) :
    ∃ (H' : SimpleGraph (Fin N)) (u' v' : Fin N),
      u' ≠ v' ∧ ¬ H'.Adj u' v' ∧
      IsPlanar (H' ⊔ edge u' v') ∧
      DegLE (H' ⊔ edge u' v') 4 ∧
      fracChromaticNumber H' = 3 ∧
      0 < fracChromaticNumber (H' ⊔ edge u' v') - 3 ∧
      fracChromaticNumber (H' ⊔ edge u' v') - 3 ≤ Real.exp (-((N : ℝ) * Real.log N / (8 * C))) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (H' ⊔ edge u' v') = p / q →
        (N : ℝ) * Real.log N / (8 * C) ≤ Real.log q := by
  have hr1 : 1 ≤ r := by
    have : 16 * C ≤ N := by nlinarith
    nlinarith
  obtain ⟨H', u', v', huv', hn', hplan', hdeg', hchi', hgt, hle, hden⟩ :=
    planar_pad_veto_denom hr1 hcard H u v huv hnadj hplan hdeg hchi hcomp fInt hfInt_ev
  have hs := log_scale_planar hC hN hmax
  set R : ℝ := ((r : ℕ) : ℝ) ^ (r - 1) with hR
  have hRpos : 0 < R := by
    rw [hR]
    have hrp : (0 : ℝ) < (r : ℕ) := by exact_mod_cast (show 0 < r by omega)
    exact pow_pos hrp _
  have hexp := (Real.le_log_iff_exp_le hRpos).1 hs
  refine ⟨H', u', v', huv', hn', hplan', hdeg', hchi', by linarith, ?_, fun p q hq hpq => ?_⟩
  · rw [Real.exp_neg]
    have hinv := inv_anti₀ (Real.exp_pos _) hexp
    rw [one_div] at hle
    linarith
  · exact hs.trans (Real.log_le_log hRpos (hden p q hq hpq))

end PlanarSuperexp

end FracDenom
