/-
Cancel a prescribed pair of named symbols that alternates at the
marks, reassigning symbols only at unmarked vertices. The criterion
is exact on every bipartite graph, at every fold.
-/
import FracDenom.ExcessMeet

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across

variable {V M Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {s : V → Bool}
    {B : V → Finset Ω} {a : M → V} {x y : Ω} {k d : ℕ}

def turn (s : V → Bool) (L : V → Finset Ω) (v : V) :=
  if s v then L v else (L v)ᶜ

theorem turn_twice (s : V → Bool) (L : V → Finset Ω) : turn s (turn s L) = L := by
  funext v; cases e : s v <;> simp [turn,e]

theorem turn_fold (F : Fold G Ω k) (hn : Fintype.card Ω = 2*k+d)
    (hs : Alternates G s) : Layered G s (turn s F.colors) k d := by
  refine ⟨hs,fun i => ?_,?_⟩
  · unfold turn
    split <;> simp [card_compl,hn,F.size]
    omega
  intro i j he hi
  have hj : s j = false := by have := hs he; grind
  simp only [turn,hi,hj,ite_true,Bool.false_eq_true,ite_false]
  exact fun _ hx => mem_compl.mpr (disjoint_left.mp (F.separate he) hx)

theorem Layered.supplement (h : Layered G s B k d)
    (hn : Fintype.card Ω = 2*k+d) (i : V) : (turn s B i).card = k := by
  cases hi : s i <;> simp [turn,h.size,hi,card_compl,hn]
  omega

theorem Layered.away (h : Layered G s B k d) {i j : V}
    (he : G.Adj i j) (hi : s i) : Disjoint (turn s B i) (turn s B j) := by
  have hj : s j = false := by have := h.sides he; grind
  simp only [turn,hi,hj,ite_true,Bool.false_eq_true,ite_false]
  exact disjoint_left.mpr fun _ hx hy => mem_compl.mp hy (h.mono he hi hx)

def Layered.fold (h : Layered G s B k d) (hn : Fintype.card Ω = 2*k+d) : Fold G Ω k where
  colors := turn s B
  size := h.supplement hn
  separate := by
    intro i j he
    by_cases hi : s i
    · exact h.away he hi
    exact (h.away he.symm (by have := h.sides he; grind)).symm

omit [Fintype Ω] [DecidableEq Ω] in
theorem Layered.apply (h : Layered G s B k d) {f : Finset Ω → Finset Ω}
    (hm : Monotone f) (hl : ∀ S, (f S).card = S.card) : Layered G s (f ∘ B) k d :=
  ⟨h.sides,fun i => (hl _).trans (h.size i),fun _ _ e hi => hm (h.mono e hi)⟩

theorem cancel (F : Fold G Ω k) (hn : Fintype.card Ω = 2*k+d) (hs : Alternates G s)
    (hk : 0 < k) (hxy : x ≠ y) (hx : ∀ i, x ∈ turn s F.colors (a i))
    (hy : ∀ i, y ∉ turn s F.colors (a i)) :
    ∃ Y : Fold G Ω k, (∀ i, Y.colors (a i) = F.colors (a i)) ∧
      (∀ v, (x ∈ Y.colors v ↔ s v) ∧ (y ∈ Y.colors v ↔ ¬s v)) ∧ Y.Part {x,y} 1 := by
  let A := turn s F.colors
  have hA : Layered G s A k d := turn_fold F hn hs
  obtain ⟨f,hf,hl,hi,he⟩ := extremes hxy
  let Y := (hA.apply hf hl).fold hn
  have hp (v) : (x ∈ Y.colors v ↔ s v) ∧ (y ∈ Y.colors v ↔ ¬s v) := by
    obtain ⟨ha,hb⟩ := he (A v) (by rw [hA.size]; split <;> omega)
      (by rw [hA.size,hn]; split <;> omega)
    change (x ∈ turn s (f ∘ A) v ↔ s v) ∧ (y ∈ turn s (f ∘ A) v ↔ ¬s v)
    cases h : s v <;> simp [turn,h,ha,hb]
  refine ⟨Y,fun i => ?_,hp,fun v => ?_⟩
  · change turn s (f ∘ A) (a i) = _
    rw [← congrFun (turn_twice s F.colors) (a i)]
    change turn s (f ∘ A) (a i) = turn s A (a i)
    have h : f (A (a i)) = A (a i) := hi _ (hx i) (hy i)
    simp only [turn,Function.comp_apply,h]
  · obtain ⟨h₁,h₂⟩ := hp v
    by_cases h : s v
    · rw [show ({x,y} ∩ Y.colors v : Finset Ω) = {x} by ext; simp; grind,card_singleton]
    rw [show ({x,y} ∩ Y.colors v : Finset Ω) = {y} by ext; simp; grind,card_singleton]

variable [Fintype V] [Fintype M]

theorem removable (F : Fold G Ω k) (hg : G.Connected) (hn : Fintype.card Ω = 2*k+d)
    (a : M → V) (hm : 2 ≤ Fintype.card M)
    (hk : slope (Fintype.card V) (Fintype.card M)*d < k) :
    ∃ Y : Fold G Ω k, (∀ i, Y.colors (a i) = F.colors (a i)) ∧
      ∃ S : Finset Ω, S.card = 2 ∧ Y.Part S 1 := by
  rcases Two.alternatives G with h|⟨r,hr⟩
  · obtain ⟨s,hs⟩ := sides hg h
    have hl := turn_fold F hn hs
    obtain ⟨x,hx⟩ := hl.symbol hg a hm hk
    obtain ⟨y,hy⟩ := (hl.reverse hn).symbol hg a hm hk
    have hy' : ∀ i, y ∉ turn s F.colors (a i) := fun i => mem_compl.mp (hy i)
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card M by omega)
    have hxy : x ≠ y := fun e => hy' i (e ▸ hx i)
    obtain ⟨Y,he,_,hp⟩ := cancel F hn hs (by omega) hxy hx hy'
    exact ⟨Y,he,{x,y},by simp [hxy],hp⟩
  have hr' : r ≤ slope (Fintype.card V) (Fintype.card M) := by
    unfold slope
    have := hr.size
    omega
  exact absurd ((chain_bound hr.1 ⟨Ω,_,hn,⟨F⟩⟩).trans
    (Nat.mul_le_mul_right _ hr')) (not_le.mpr hk)

def limit (N m : ℕ) := min (N-2) (slope N (max m 2))

theorem has_pair (F : Fold G Ω k) (hg : G.Connected) (hn : Fintype.card Ω = 2*k+d)
    (a : M → V) {i j : V} (he : G.Adj i j)
    (hk : limit (Fintype.card V) (Fintype.card M)*d < k) :
    ∃ Y : Fold G Ω k, (∀ i, Y.colors (a i) = F.colors (a i)) ∧
      ∃ S : Finset Ω, S.card = 2 ∧ Y.Part S 1 := by
  classical
  rw [limit,min_mul_of_nonneg _ _ (Nat.zero_le _),min_lt_iff] at hk
  rcases hk with hk|hk
  · exact ⟨F,fun _ => rfl,alternating_pair F hg hn he hk⟩
  by_cases hm : 2 ≤ Fintype.card M
  · rw [max_eq_left hm] at hk
    exact removable F hg hn a hm hk
  have hp : ∃ v, ∀ i, a i = v := by
    by_cases h : Nonempty M
    · obtain ⟨u⟩ := h
      exact ⟨a u,fun j => congrArg a (Fintype.card_le_one_iff.mp (by omega) j u)⟩
    exact ⟨i,fun j => (h ⟨j⟩).elim⟩
  obtain ⟨v,hv⟩ := hp
  rw [max_eq_right (by omega)] at hk
  obtain ⟨Y,hy,hp⟩ := removable F hg hn (fun _ : Fin 2 => v) (by simp) (by simpa)
  exact ⟨Y,fun i => by rw [hv]; exact hy 0,hp⟩

end FracDenom.Excess
