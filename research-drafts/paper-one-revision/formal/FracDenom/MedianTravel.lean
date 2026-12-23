/-
Move prescribed backgrounds through the graph while reserving one letter.
-/
import FracDenom.MedianAcross

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

omit [DecidableEq Ω] in
theorem Board.travel (h : Board c s t G F) (hc : G.Connected)
    (P : V → Finset α → Prop) {R : Finset α} (hr : R.card ≤ 1)
    (hs : ∀ ⦃v w⦄, G.Adj v w → ∀ ⦃H K⦄, H.card = s-1 → K.card = s-1 →
      Disjoint H K → Disjoint H R → Disjoint K R → P v H → P w K)
    (hh : H.card = s-1) (hd : Disjoint H R) (hp : P v H) :
    ∀ w (K : Finset α), K.card = s-1 → Disjoint K R → P w K := by
  have spare (H K : Finset α) (hh : H.card = s-1) (hk : K.card = s-1) :
      ∃ L : Finset α, L.card = s-1 ∧ Disjoint H L ∧ Disjoint K L ∧ Disjoint L R := by
    obtain ⟨L,hL,hL'⟩ := exists_subset_card_eq (show s-1 ≤ ((H ∪ K ∪ R)ᶜ).card by
      rw [card_compl]
      have := h.long
      have := card_union_le H K
      have := card_union_le (H ∪ K) R
      omega)
    have hg : Disjoint L (H ∪ K ∪ R) := disjoint_left.mpr fun _ e => mem_compl.mp (hL e)
    have hf := hg.symm.mono_left subset_union_left
    exact ⟨_,hL',hf.mono_left subset_union_left,hf.mono_left subset_union_right,
      hg.mono_right subset_union_right⟩
  let all (y : V) := ∀ K : Finset α, K.card = s-1 → Disjoint K R → P y K
  have he (y z) (e : G.Adj y z) (hy : all y) : all z := by
    intro K hk hg
    obtain ⟨L,hl,hl',-,hf⟩ := spare K K hk hk
    exact hs e hl hk hl'.symm hf hg (hy L hl hf)
  have hv : all v := by
    intro K hk hg
    obtain ⟨y,e⟩ := h.frames.next v
    obtain ⟨L,hl,h₁,h₂,hf⟩ := spare H K hh hk
    exact hs e.symm hl hk h₂.symm hf hg (hs e hh hl h₁ hd hf hp)
  suffices hf : ∀ y z, G.Walk y z → all y → all z by
    intro w
    exact hf _ _ (hc.preconnected v w).some hv
  intro y z p
  induction p with
  | nil => exact id
  | cons e _ ih => exact fun hy => ih (he _ _ e hy)

def AllOn (c s t : ℕ) (F : V → Finset α → Finset Ω) :=
  ∀ v (H : Finset α), H.card = s-1 → On c t F v H

theorem Board.all_on (h : Board c s t G F) (hc : G.Connected)
    (hh : H.card = s-1) (hu : On c t F v H) : AllOn c s t F := by
  intro w K hk
  apply h.travel hc (On c t F) (R := ∅) (by simp) _ hh (by simp) hu w K hk (by simp)
  intro i j e A B ha hb he _ _
  exact h.on_next e ha hb he

def Copy (s : ℕ) (F : V → Finset α → Finset Ω) (r : α → Ω) :=
  ∀ v (H : Finset α), H.card = s-1 → ∀ x ∉ H, Reads F v H x (r x)

theorem Board.copy (h : Board c s t G F) (hc : G.Connected)
    (u : AllOn c s t F) : ∃ r, Copy s F r := by
  obtain ⟨v⟩ := hc.nonempty
  have aux (x : α) : ∃ a, ∀ w (K : Finset α), K.card = s-1 → x ∉ K → Reads F w K x a := by
    obtain ⟨H,hh,he⟩ := exists_subset_card_eq (show s-1 ≤ (({x} : Finset α)ᶜ).card by
      rw [card_compl,card_singleton]; have := h.long; omega)
    have hx : x ∉ H := fun e => mem_compl.mp (hh e) (mem_singleton_self _)
    obtain ⟨a,ha⟩ := (h.tests v he).label (u _ _ he) (mem_compl.mpr hx)
    refine ⟨a,fun w K hk hn => ?_⟩
    apply h.travel hc (fun i A => Reads F i A x a) (R := {x}) (by simp)
      _ he (by simpa using hx) ha w K hk (by simpa using hn)
    intro i j e A B h₁ h₂ hg hi hj
    exact h.read_next e h₁ h₂ hg (by simpa using hi) (by simpa using hj) (u _ _ h₁)
  choose r hr using aux
  exact ⟨r,fun w K hk x => hr x w K hk⟩

end FracDenom.Median
