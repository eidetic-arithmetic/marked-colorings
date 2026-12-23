/-
At a graph edge, disjoint backgrounds transfer both the wide-row property and every shared letter.
-/
import FracDenom.MedianMatrix

open Finset SimpleGraph
namespace FracDenom.Median

variable {α Ω V : Type} [Fintype α] [DecidableEq α] [Fintype Ω] [DecidableEq Ω]
    {c s t : ℕ} {G : SimpleGraph V} {F : V → Finset α → Finset Ω}
    {v w u : V} {H K L A X Y : Finset α} {x y : α} {a b : Ω}

def On (c t : ℕ) (F : V → Finset α → Finset Ω) (v : V) (H : Finset α) :=
  Active c t (row F v H) Hᶜ

def Reads (F : V → Finset α → Finset Ω) (v : V) (H : Finset α) (x : α) (a : Ω) :=
  Label (row F v H) Hᶜ x a

theorem Board.across (h : Board c s t G F) (e : G.Adj v w)
    (hh : H.card = s-1) (hk : K.card = s-1) (hd : Disjoint H K) (u : On c t F v H)
    (ha : A ⊆ (H ∪ K)ᶜ) (he : A.card = c+1) :
    On c t F w K ∧ ∀ x ∈ A, ∃ a, Label (row F v H) A x a ∧ Label (row F w K) A x a := by
  have h1 : A ⊆ Hᶜ := fun _ hx => mem_compl.mpr fun h₀ => mem_compl.mp (ha hx) (mem_union_left _ h₀)
  have h2 : A ⊆ Kᶜ := fun _ hx => mem_compl.mpr fun h₀ => mem_compl.mp (ha hx) (mem_union_right _ h₀)
  obtain ⟨f,i,j,hf,hi,hj⟩ := h.matrix e hh hk hd ha he
  have hn : ¬ Narrow t (f i) := by
    rw [hi]
    exact ((h.tests v hh).fan u h1 he).wide (Subset.refl _) (by have := h.three; omega)
  obtain ⟨r,hr,hr'⟩ := hf.full (by rw [h.output,Fintype.card_fin])
    (by rw [Fintype.card_coe,Fintype.card_fin,he]) hn
  obtain ⟨S,hs,hu⟩ := hr' i
  obtain ⟨T,ht,hv⟩ := hr' j
  rw [hi] at hu
  rw [hj] at hv
  have hg : Fan t (row F w K) A := ⟨r,hr,T,ht,hv⟩
  refine ⟨⟨A,h2,he,hg.wide (Subset.refl _) (by have := h.three; omega)⟩,?_⟩
  intro x hx
  exact ⟨_,fan_letter hr hu hx,fan_letter hr hv hx⟩

theorem Board.on_next (h : Board c s t G F) (e : G.Adj v w)
    (hh : H.card = s-1) (hk : K.card = s-1) (hd : Disjoint H K) (u : On c t F v H) :
    On c t F w K := by
  obtain ⟨A,ha,he⟩ := exists_subset_card_eq (h.supply hh hk)
  exact (h.across e hh hk hd u ha he).1

theorem Board.read_next (h : Board c s t G F) (e : G.Adj v w)
    (hh : H.card = s-1) (hk : K.card = s-1) (hd : Disjoint H K)
    (hx : x ∉ H) (hy : x ∉ K) (u : On c t F v H) (r : Reads F v H x a) : Reads F w K x a := by
  have hx' : ({x} : Finset α) ⊆ (H ∪ K)ᶜ := by simp [hx,hy]
  obtain ⟨A,hu,ha,he⟩ := exists_subsuperset_card_eq hx' (by simp) (h.supply hh hk)
  obtain ⟨g,hg⟩ := h.across e hh hk hd u ha he
  obtain ⟨b,hb,hb'⟩ := hg x (hu (mem_singleton_self _))
  obtain ⟨d,hd'⟩ := (h.tests w hk).label g (mem_compl.mpr hy)
  have hf : 1 < A.card := by have := h.three; omega
  have h1 : Label (row F v H) A x a :=
    fun y h' e' => r y (mem_compl.mpr fun hh => mem_compl.mp (ha h') (mem_union_left _ hh)) e'
  have h2 : Label (row F w K) A x d :=
    fun y h' e' => hd' y (mem_compl.mpr fun hh => mem_compl.mp (ha h') (mem_union_right _ hh)) e'
  rw [h1.eq hb hf,hb'.eq h2 hf]
  exact hd'

end FracDenom.Median
