/-
On the smaller-list side each new vertex can lose at most d
symbols. The larger-list side need not lose any. Use the bound
on the two sides of a smallest tree meeting the marks.
-/
import FracDenom.ExcessSpan

open Finset SimpleGraph
namespace FracDenom.Excess

variable {V M W Ω : Type} [Fintype V] [Fintype M] [Fintype W] [Fintype Ω] [DecidableEq Ω]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : V → Bool}
    {B : V → Finset Ω} {k d : ℕ}

structure Layered (G : SimpleGraph V) (s : V → Bool) (B : V → Finset Ω) (k d : ℕ) : Prop where
  sides : Alternates G s
  size : ∀ i, (B i).card = if s i then k else k+d
  mono : ∀ ⦃i j⦄, G.Adj i j → s i → B i ⊆ B j

omit [Fintype V] in
theorem Layered.reverse (h : Layered G s B k d) (hn : Fintype.card Ω = 2*k+d) :
    Layered G (fun i => !(s i)) (fun i => (B i)ᶜ) k d := by
  constructor
  · intro i j he
    simpa using h.sides he
  · intro i
    rw [card_compl,hn,h.size]
    cases s i <;> simp <;> omega
  intro i j he hi
  have ha := h.sides he
  exact compl_le_compl (h.mono he.symm (by cases e : s j <;> simp [e] at *; grind))

omit [Fintype V] [Fintype W] [Fintype Ω] [DecidableEq Ω] in
theorem Layered.map (h : Layered G s B k d) {g : W → V}
    (he : ∀ ⦃i j⦄, H.Adj i j → G.Adj (g i) (g j)) :
    Layered H (s ∘ g) (B ∘ g) k d :=
  ⟨fun _ _ e => h.sides (he e),fun _ => h.size _,fun _ _ e => h.mono (he e)⟩

omit [Fintype Ω] in
theorem Layered.grow (h : Layered G s B k d) (hg : G.Connected)
    {S : Finset V} (hs : S.Nonempty) {D : Finset Ω} (hd : ∀ i ∈ S, D ⊆ B i)
    (hc : k+d ≤ D.card + (S.filter fun v => s v).card*d) :
    ∃ U : Finset Ω, (∀ i, U ⊆ B i) ∧ k+d ≤ U.card + (univ.filter fun v => s v).card*d := by
  classical
  generalize hn : Fintype.card V - S.card = n
  induction n generalizing S D with
  | zero =>
    have e := (card_eq_iff_eq_univ S).mp (by have := card_le_univ S; omega)
    subst S
    exact ⟨D,fun i => hd i (mem_univ _),hc⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! hb
      rw [eq_univ_iff_forall.mpr hb,card_univ] at hn
      omega
    obtain ⟨w⟩ := hg.preconnected a b
    obtain ⟨e,_,hx,hy⟩ := w.exists_boundary_dart (S : Set V) ha hb
    let T := insert e.snd S
    have he : Fintype.card V - T.card = n := by
      unfold T; rw [card_insert_of_notMem hy]; omega
    have hp := h.sides e.adj
    by_cases hi : s e.fst
    · have hj : s e.snd = false := by cases e' : s e.snd <;> simp [hi,e'] at *
      apply ih (insert_nonempty ..) (D := D) _ _ he
      · intro i hu
        rcases mem_insert.mp hu with rfl|h'
        · exact (hd _ hx).trans (h.mono e.adj hi)
        exact hd _ h'
      simpa [filter_insert,hj] using hc
    have hj : s e.snd := by cases e' : s e.snd <;> simp [hi,e'] at *
    apply ih (insert_nonempty ..) (D := D ∩ B e.snd) _ _ he
    · intro i hu
      rcases mem_insert.mp hu with rfl|h'
      · exact inter_subset_right
      exact inter_subset_left.trans (hd _ h')
    have hu := card_le_card (union_subset (hd _ hx) (h.mono e.adj.symm hj))
    have hh := card_union_add_card_inter D (B e.snd)
    rw [h.size,ite_eq_right hi] at hu
    rw [h.size,ite_eq_left hj] at hh
    have hn' : e.snd ∉ S.filter (fun v => s v) := fun hh => hy (mem_filter.mp hh).1
    rw [filter_insert,ite_eq_left hj,card_insert_of_notMem hn',Nat.succ_mul]
    omega

omit [Fintype Ω] in
theorem Layered.common (h : Layered G s B k d) (hg : G.Connected) :
    ∃ U : Finset Ω, (∀ i, U ⊆ B i) ∧ k+d ≤ U.card + (univ.filter fun v => s v).card*d := by
  classical
  obtain ⟨a⟩ := hg.nonempty
  apply h.grow hg (singleton_nonempty a) (D := B a)
  · simp
  rw [h.size]
  cases ha : s a <;> simp [filter_singleton,ha]

def slope (N m : ℕ) := (N+m-3)/2

omit [Fintype Ω] in
theorem Layered.symbol (h : Layered G s B k d) (hg : G.Connected)
    (a : M → V) (hm : 2 ≤ Fintype.card M)
    (hk : slope (Fintype.card V) (Fintype.card M)*d < k) :
    ∃ x, ∀ i, x ∈ B (a i) := by
  obtain ⟨U,i,T,t,g,b,ht,hp,hu,he,hb⟩ := tree hg a
  have hh := h.map he
  have hl := side_count ht hp hh.sides hm
  obtain ⟨D,hd,hc⟩ := hh.common ht.1
  have hx : (univ.filter (fun i => (s ∘ g) i)).card ≤
      slope (Fintype.card V) (Fintype.card M) + 1 := by unfold slope; omega
  have he' := Nat.mul_le_mul_right d hx
  rw [Nat.succ_mul] at he'
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < D.card by omega)
  exact ⟨x,fun j => by rw [← hb j]; exact hd (b j) hx⟩

end FracDenom.Excess
