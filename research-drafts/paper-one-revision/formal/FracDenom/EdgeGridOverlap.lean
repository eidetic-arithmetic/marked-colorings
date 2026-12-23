/-
Two rows cannot attain the extremal count simultaneously without overlap.
-/
import FracDenom.EdgeGridOneBox

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

omit [Fintype V] [Fintype I] in
theorem bridge (k : e.card = 2) (l : f.card = 2) :
    ∃ g : Finset V, g.card = 2 ∧ Meet g e ∧ Meet g f := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < e.card)
  obtain ⟨y,hy,d⟩ := exists_mem_ne (by omega : 1 < f.card) x
  exact ⟨{x,y},card_pair d.symm,⟨x,by simp,hx⟩,⟨y,by simp,hy⟩⟩

omit [Fintype I] in
theorem Free.maximum {U : I → Finset (Finset V)} (p : Free U)
    (n : 6 ≤ Fintype.card V) (m : 2*Fintype.card V-3 ≤ (U r).card) :
    ∃ f : Finset V, f.card = 2 ∧ ∀ e : Finset V, e.card = 2 → Meet e f → e ∈ U r := by
  obtain ⟨f,k,h⟩ := p.comparison r
  refine ⟨f,k,fun e he l => ?_⟩
  by_contra z
  have q : insert e (U r) ⊆ pairs univ :=
    insert_subset (mem_powersetCard.mpr ⟨subset_univ _,he⟩) (p.in_all r)
  have g := meet_le q (by rw [card_univ]; omega) k (by
    intro a ha
    rcases mem_insert.mp ha with rfl|b
    · exact l
    exact h b)
  rw [card_insert_of_notMem z,card_univ] at g
  omega

omit [Fintype I] in
theorem Free.large_row {U : I → Finset (Finset V)} (p : Free U)
    (n : 6 ≤ Fintype.card V) (w : Y.card = 2) (z : rows U Y = 2*Fintype.card V-2) :
    ∃ r ∈ Y, 2*Fintype.card V-3 ≤ (U r).card := by
  have h := p.sizes (S:=univ) (by rw [card_univ]; omega) Y
  rw [p.whole,card_univ,w,z] at h
  rcases h with i|i|⟨r,hr,i⟩
  · omega
  · omega
  exact ⟨r,hr,by omega⟩

theorem Cover.not_two_rows (p : Cover 1 P R M T) (w : (zeros R).card = 2)
    (m : M.card = Fintype.card I) (z : zeros P = univ) : False := by
  obtain ⟨g,h⟩ := p.two_rows w m z
  have : Nonempty I := Fintype.card_pos_iff.mp (by have := p.size; omega)
  choose! i hi qi using fun o ho => (p.free o ho).large_row p.alphabet w (g o ho)
  obtain ⟨u,hu,v,hv,n,y⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=i)
    (s:=M) (t:=zeros R) (by have := p.size; omega) (fun o ho => hi o ho)
  obtain ⟨a,ha,pa⟩ := (p.free u hu).maximum p.alphabet (qi u hu)
  obtain ⟨b,hb,pb⟩ := (p.free v hv).maximum p.alphabet (qi v hv)
  obtain ⟨e,l,o,k⟩ := bridge ha hb
  have hs : {u,v} ⊆ hits M T (i u) e := by
    apply insert_subset
    · exact mem_filter.mpr ⟨hu,pa e l o⟩
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,y.symm ▸ pb e l k⟩)
  have := card_le_card hs
  rw [card_pair n,h _ (hi u hu) e l] at this
  omega

end FracDenom.EdgeGrid
