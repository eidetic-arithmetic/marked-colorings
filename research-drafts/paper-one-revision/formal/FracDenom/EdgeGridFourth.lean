/-
Two free names cannot repeat on all pairs of four letters.
-/
import FracDenom.EdgeGridOverlap

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {Ω : Type} {M : Finset Ω} {o : Ω}
variable {T : Ω → I → Finset (Finset V)} {P : V → ℕ} {R : I → ℕ} {h t c : ℕ}
variable [Fintype V] [Fintype I]

theorem fixed_of_cover (p : Cover 1 P R M T) (w : M.card < (zeros R).card)
    (he : e ∈ pairs (zeros P)) : ∃ o ∈ M, Fixed (T o) e := by
  have : Nonempty Ω := by
    obtain ⟨a,_⟩ := card_pos.mp p.one_range.2.2
    exact ⟨a⟩
  have q (r : I) (hr : r ∈ zeros R) : ∃ o, o ∈ hits M T r e :=
    card_pos.mp (p.zero_edge he hr)
  choose! a ha using q
  obtain ⟨r,hr,s,hs,d,k⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=a) w
    (fun r hr => (mem_filter.mp (ha r hr)).1)
  obtain ⟨i,j⟩ := mem_filter.mp (ha r hr)
  rw [k] at i j
  exact ⟨a s,i,fixed_of_two j (mem_filter.mp (ha s hs)).2 d⟩

theorem Free.missing {U : I → Finset (Finset V)} (p : Free U) (q : (pinned U b).card = 2)
    (k : x ≠ b) (l : x ∉ pinned U b) (r : I) : ∀ y, ¬Fixed U {x,y} := by
  intro y f
  obtain ⟨s,_,g⟩ := f.other r
  by_cases d : b ∈ ({x,y} : Finset V)
  · have t : b = y := (mem_singleton.mp ((mem_insert.mp d).resolve_left k.symm))
    subst y
    rw [pair_comm] at f
    exact l (mem_pinned.mpr ⟨k,f⟩)
  have := p.off_eq q g d
  exact l (this ▸ (show x ∈ ({x,y} : Finset V) by simp))

theorem four_pins {U W : I → Finset (Finset V)} (p : Free U) (q : Free W)
    (c : Z.card = 4) (r : I) (h : ∀ x ∈ Z, Z.erase x ⊆ pinned U x ∪ pinned W x) : False := by
  have l (x) (hx : x ∈ Z) : 3 ≤ (pinned U x).card + (pinned W x).card := by
    have := (card_le_card (h x hx)).trans (card_union_le _ _)
    rwa [card_erase_of_mem hx,c] at this
  have v {b : V} {A B : I → Finset (Finset V)} (j : Free A) (t : Free B)
      (s : ∀ x ∈ Z, 3 ≤ (pinned A x).card + (pinned B x).card) (hb : b ∈ Z) :
      (pinned A b).card ≤ 1 := by
    by_contra! m
    have a := j.pinned_cap b
    have n : ¬Z.erase b ⊆ pinned A b := by
      intro u
      have := card_le_card u
      rw [card_erase_of_mem hb] at this
      omega
    obtain ⟨x,hx,k⟩ := not_subset.mp n
    obtain ⟨d,g⟩ := mem_erase.mp hx
    have f : pinned A x = ∅ := eq_empty_iff_forall_notMem.mpr
      fun y hy => j.missing (by omega) d k r y (mem_pinned.mp hy).2
    have e := s x g
    rw [f,card_empty] at e
    have := t.pinned_cap x
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Z.card by omega)
  have : 3 ≤ (pinned U a).card + (pinned W a).card := l a ha
  have := v (b:=a) p q l ha
  have := v (b:=a) q p (fun x hx => by rw [add_comm]; exact l x hx) ha
  omega

theorem Cover.not_four (p : Cover 1 P R M T) (z : (zeros P).card = 4) (m : M.card = 2) :
    False := by
  have l := p.one_le
  have := zeros_le R
  have := p.size
  have w : M.card < (zeros R).card := by omega
  obtain ⟨u,v,_,k⟩ := card_eq_two.mp m
  obtain ⟨r,_⟩ := p.zr
  refine four_pins (p.free u (by simp [k])) (p.free v (by simp [k])) z r ?_
  intro x hx y hy
  obtain ⟨n,g⟩ := mem_erase.mp hy
  obtain ⟨o,ho,f⟩ := fixed_of_cover p w (in_pair hx g n.symm)
  rw [k,mem_insert,mem_singleton] at ho
  rcases ho with rfl|rfl
  · exact mem_union_left _ (mem_pinned.mpr ⟨n,f⟩)
  exact mem_union_right _ (mem_pinned.mpr ⟨n,f⟩)

end FracDenom.EdgeGrid
