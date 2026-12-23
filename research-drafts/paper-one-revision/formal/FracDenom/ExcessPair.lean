/-
If the fold is large compared with the spare symbols, the coloring
already contains a two-symbol subpalette of fold one. No color at
any vertex is changed.
-/
import FracDenom.Parts
import FracDenom.ExcessSplit

open Finset SimpleGraph
namespace FracDenom.Excess

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {k d : ℕ} (F : Fold G Ω k) {a b : V}

def Opposite (S : Finset V) (a : V) (D : Finset Ω) :=
  ∀ ⦃x y⦄, x ∈ F.colors a → x ∉ D → y ∉ F.colors a → y ∉ D →
    ∀ i ∈ S, (x ∈ F.colors i ↔ y ∉ F.colors i)

def missing (a b : V) := univ \ (F.colors a ∪ F.colors b)

omit [Fintype V] [DecidableEq V] in
theorem missed (hn : Fintype.card Ω = 2*k+d) (he : G.Adj a b) :
    (missing F a b).card = d := by
  rw [missing,card_sdiff_of_subset (subset_univ _),card_univ,hn,
    card_union_of_disjoint (F.separate he),F.size,F.size]
  omega

omit [Fintype V] [DecidableEq V] in
theorem edge_flip {x : Ω} (he : G.Adj a b) (hx : x ∉ missing F a b) :
    x ∈ F.colors b ↔ x ∉ F.colors a := by
  exact ⟨fun h₁ h₂ => disjoint_left.mp (F.separate he) h₂ h₁,
    fun h₁ => by
      by_contra h₂
      exact hx (mem_sdiff.mpr ⟨mem_univ _,by simp [h₁,h₂]⟩)⟩

omit [Fintype V] in
theorem add_vertex {S : Finset V} {o : V} {D : Finset Ω} (h : Opposite F S o D)
    (ha : a ∈ S) (he : G.Adj a b) :
    Opposite F (insert b S) o (D ∪ missing F a b) := by
  intro x y hx hx' hy hy' i hi
  have hr := h hx (fun h => hx' (mem_union_left _ h)) hy (fun h => hy' (mem_union_left _ h))
  rcases mem_insert.mp hi with rfl|h'
  · rw [edge_flip F he (fun h => hx' (mem_union_right _ h)),
      edge_flip F he (fun h => hy' (mem_union_right _ h)),hr a ha]
  exact hr i h'

theorem grow (hg : G.Connected) (hn : Fintype.card Ω = 2*k+d) (_he : G.Adj a b)
    {S : Finset V} (ha : a ∈ S) {D : Finset Ω} (hd : missing F a b ⊆ D)
    (h : Opposite F S a D) :
    ∃ U : Finset Ω, missing F a b ⊆ U ∧ U.card ≤ D.card + (Fintype.card V-S.card)*d ∧
      Opposite F univ a U := by
  generalize hn' : Fintype.card V - S.card = n
  induction n generalizing S D with
  | zero =>
    have hs := (card_eq_iff_eq_univ S).mp (by have := card_le_univ S; omega)
    exact ⟨D,hd,by simp,hs ▸ h⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
      by_contra! hv
      rw [eq_univ_iff_forall.mpr hv,card_univ] at hn'
      omega
    obtain ⟨w⟩ := hg.preconnected a v
    obtain ⟨e,_,hx,hy⟩ := w.exists_boundary_dart (S : Set V) ha hv
    have hs : (insert e.snd S).card = S.card + 1 := card_insert_of_notMem hy
    obtain ⟨U,hu,hc,ho⟩ :=
      ih (show a ∈ insert e.snd S from mem_insert_of_mem ha) (hd.trans subset_union_left)
        (add_vertex F h hx e.adj) (by omega)
    have hl := card_union_le D (missing F e.fst e.snd)
    rw [missed F hn e.adj] at hl
    exact ⟨U,hu,by rw [Nat.succ_mul]; omega,ho⟩

/-- The number of discarded symbols can be bounded before choosing the pair. -/
theorem residue (hg : G.Connected) (hn : Fintype.card Ω = 2*k+d) (he : G.Adj a b) :
    ∃ U : Finset Ω, missing F a b ⊆ U ∧ U.card ≤ (Fintype.card V-1)*d ∧
      Opposite F univ a U := by
  have hh : Opposite F {a} a ∅ := by
    intro x y hx _ hy _ i hi
    obtain rfl := mem_singleton.mp hi
    simp [hx,hy]
  have hk := add_vertex F hh (mem_singleton_self _) he
  rw [empty_union] at hk
  obtain ⟨U,hu,hc,ho⟩ := grow F hg hn he (mem_insert_of_mem (mem_singleton_self a)) Subset.rfl hk
  have hs : (insert b ({a} : Finset V)).card = 2 := by simp [he.ne.symm]
  have hx := card_le_univ (insert b ({a} : Finset V))
  rw [hs,missed F hn he] at hc
  rw [hs] at hx
  refine ⟨U,hu,hc.trans_eq ?_,ho⟩
  rw [show Fintype.card V - 1 = Fintype.card V - 2 + 1 by omega,Nat.succ_mul,add_comm]

theorem alternating_pair (hg : G.Connected) (hn : Fintype.card Ω = 2*k+d)
    (he : G.Adj a b) (hk : (Fintype.card V - 2)*d < k) :
    ∃ S : Finset Ω, S.card = 2 ∧ F.Part S 1 := by
  obtain ⟨U,hu,hc,ho⟩ := residue F hg hn he
  have hs : 2 ≤ Fintype.card V := by
    simpa [he.ne] using card_le_univ ({a,b} : Finset V)
  have h : k < (univ \ U).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hn]
    rw [show Fintype.card V - 1 = Fintype.card V - 2 + 1 by omega,Nat.succ_mul] at hc
    omega
  have hd (v : V) : ∃ x, x ∉ U ∧ x ∉ F.colors v := by
    obtain ⟨x,hx,hy⟩ := not_subset.mp (show ¬univ \ U ⊆ F.colors v from
      fun h' => (not_le.mpr h) ((card_le_card h').trans_eq (F.size v)))
    exact ⟨x,(mem_sdiff.mp hx).2,hy⟩
  obtain ⟨x,hx,hb⟩ := hd b
  obtain ⟨y,hy,ha⟩ := hd a
  have hx' : x ∈ F.colors a := by
    by_contra hh
    exact hb ((edge_flip F he (fun h => hx (hu h))).mpr hh)
  have hne : x ≠ y := fun e => ha (e ▸ hx')
  refine ⟨{x,y},by simp [hne],fun i => ?_⟩
  have ht := ho hx' hx ha hy i (mem_univ i)
  by_cases h : y ∈ F.colors i
  · have hx'' : x ∉ F.colors i := fun hh => ht.mp hh h
    rw [show ({x,y} ∩ F.colors i : Finset Ω) = {y} by ext; simp; grind,card_singleton]
  have hx'' := ht.mpr h
  rw [show ({x,y} ∩ F.colors i : Finset Ω) = {x} by ext; simp; grind,card_singleton]

end FracDenom.Excess
