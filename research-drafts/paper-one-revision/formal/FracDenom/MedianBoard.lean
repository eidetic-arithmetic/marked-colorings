/-
An integer threshold, a graph covered by cliques, and a map on a product with a Kneser factor.
-/
import FracDenom.MedianPacks

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

structure Frame (c : ℕ) (G : SimpleGraph V) : Prop where
  next : ∀ v, ∃ w, G.Adj v w
  through : ∀ {v w}, G.Adj v w → ∃ p : Fin c → V, ∃ i j, i ≠ j ∧
    p i = v ∧ p j = w ∧ ∀ k l, k ≠ l → G.Adj (p k) (p l)

structure Board (c s t : ℕ) (G : SimpleGraph V) (F : V → Finset α → Finset Ω) : Prop where
  three : 3 ≤ c
  pos : 0 < s
  input : c*s+1 ≤ Fintype.card α
  output : Fintype.card Ω = c*t+1
  frames : Frame c G
  size : ∀ v X, X.card = s → (F v X).card = t
  separate : ∀ {v w}, G.Adj v w → ∀ {X Y}, X.card = s → Y.card = s →
    Disjoint X Y → Disjoint (F v X) (F w Y)

def row (F : V → Finset α → Finset Ω) (v : V) (H : Finset α) (x : α) := F v (insert x H)

omit [DecidableEq α] [DecidableEq Ω] in
theorem Board.long (h : Board c s t G F) : 3*s+1 ≤ Fintype.card α :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right s h.three) 1).trans h.input

omit [DecidableEq α] [DecidableEq Ω] in
theorem Board.strip (h : Board c s t G F) : c*(s-1)+c+1 ≤ Fintype.card α := by
  have hp : Nat.succ (s-1) = s := Nat.sub_add_cancel h.pos
  rw [← Nat.mul_succ,hp]
  exact h.input

omit [DecidableEq Ω]

theorem Board.room (h : Board c s t G F) (hh : H.card = s-1) :
    c+1 ≤ (Hᶜ).card := by
  rw [card_compl,hh]
  have ht := h.strip
  have hl := Nat.mul_le_mul_right (s-1) h.three
  omega

theorem Board.supply (h : Board c s t G F) (hh : H.card = s-1) (hk : K.card = s-1) :
    c+1 ≤ ((H ∪ K)ᶜ).card := by
  rw [card_compl]
  have ht := h.strip
  have hl := Nat.mul_le_mul_right (s-1) h.three
  have := card_union_le H K
  omega

theorem Board.inserted (h : Board c s t G F) (hh : H.card = s-1) (hx : x ∉ H) :
    (insert x H).card = s := by rw [card_insert_of_notMem hx,hh,Nat.sub_add_cancel h.pos]

theorem Board.free (h : Board c s t G F) (hh : H.card = s-1) (x : α) :
    ∃ K : Finset α, K.card = s-1 ∧ Disjoint H K ∧ x ∉ K := by
  obtain ⟨K,hk,hk'⟩ := exists_subset_card_eq (show s-1 ≤ ((insert x H)ᶜ).card by
    rw [card_compl]; have := h.long; have := card_insert_le x H; omega)
  have hd : Disjoint K (insert x H) := disjoint_left.mpr fun _ e => mem_compl.mp (hk e)
  exact ⟨K,hk',hd.symm.mono_left (subset_insert ..),disjoint_right.mp hd (mem_insert_self ..)⟩

end FracDenom.Median
