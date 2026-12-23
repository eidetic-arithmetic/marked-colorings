/-
Frequencies in stars, two incident pairs and their union.
-/
import FracDenom.TriplesDuo

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


@[simp] theorem star_freq (h : x ∈ U) (j : z ∈ U) :
    freq (star U x) z = if z = x then U.card-1 else 1 := by
  by_cases w : z = x
  · subst z
    rw [← through_card (show Through (star U x) x from fun _ g => (mem_filter.mp g).2),
      star_card h]
    simp
  have l : atLetter (star U x) z = {{z,x}} := by
    ext e
    simp only [at_iff,EdgeGrid.star,mem_filter,mem_singleton]
    exact ⟨fun ⟨⟨i,a⟩,b⟩ => eq_edge (size i) b a w,by
      rintro rfl; exact ⟨⟨in_pair j h w,by simp⟩,by simp⟩⟩
  rw [freq,l,card_singleton]
  simp [w]

@[simp] theorem one_freq (e : Finset V) (z : V) :
    freq {e} z = if z ∈ e then 1 else 0 := by
  simp [freq,atLetter,filter_singleton]
  split <;> simp

theorem freq_insert (n : e ∉ P) (z : V) :
    freq (insert e P) z = freq P z + if z ∈ e then 1 else 0 := by
  simp only [freq,atLetter,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [n])]
  omega

theorem freq_two (h : a ≠ b) (x z : V) :
    freq {{x,a},{x,b}} z = (if z ∈ ({x,b} : Finset V) then 1 else 0) +
      if z ∈ ({x,a} : Finset V) then 1 else 0 := by
  rw [freq_insert (by simp [same_end,h]),one_freq]

theorem star_pair (m : a ∈ U) (p : b ∈ U) (n : a ≠ b) :
    star U a ∩ star U b = {{a,b}} := by
  ext e
  simp only [mem_inter,EdgeGrid.star,mem_filter,mem_singleton]
  exact ⟨fun ⟨⟨i,l⟩,_,k⟩ => eq_edge (size i) l k n,by rintro rfl; simp [in_pair m p n]⟩

theorem stars_total (m : a ∈ U) (p : b ∈ U) (n : a ≠ b) :
    (star U a ∪ star U b).card = 2*U.card-3 := by
  have h := card_union_add_card_inter (star U a) (star U b)
  rw [star_pair m p n,card_singleton,star_card m,star_card p] at h
  omega

theorem stars_freq (m : a ∈ U) (p : b ∈ U) (n : a ≠ b) (j : z ∈ U) :
    freq (star U a ∪ star U b) z =
      if z ∈ ({a,b} : Finset V) then U.card-1 else 2 := by
  have h := card_union_add_card_inter (atLetter (star U a) z) (atLetter (star U b) z)
  have t : atLetter (star U a) z ∩ atLetter (star U b) z = atLetter {{a,b}} z := by
    rw [← star_pair m p n]
    ext; simp; tauto
  have s : atLetter (star U a) z ∪ atLetter (star U b) z =
      atLetter (star U a ∪ star U b) z := by
    ext; simp; tauto
  rw [t,s] at h
  change freq (star U a ∪ star U b) z + freq {{a,b}} z = freq (star U a) z + freq (star U b) z at h
  rw [star_freq m j,star_freq p j,one_freq] at h
  simp only [mem_insert,mem_singleton] at h ⊢
  split_ifs at * <;> first | omega | grind

theorem Duo.along (p : Duo W A x y U) (l : Through (side A x y) z) :
    star U z ⊆ side A y x := by
  intro e h
  obtain ⟨k,w⟩ := mem_filter.mp h
  exact p.swap.completion k fun _ m => ⟨z,l m,w⟩

theorem Duo.two_stars (p : Duo W A x y U) (v : side A x y = {{a,b}}) :
    side A y x = star U a ∪ star U b := by
  have q : {a,b} ∈ side A x y := by simp [v]
  apply Subset.antisymm
  · intro e h
    rcases meet_pair.mp (p.cross y x h q) with w|w <;>
      simp [EdgeGrid.star,p.swap.subset h,w]
  intro e h
  rcases mem_union.mp h with w|w
  · exact p.swap.completion (mem_filter.mp w).1 (by
      intro f k; rw [v] at k; obtain rfl := mem_singleton.mp k
      exact ⟨a,by simp,(mem_filter.mp w).2⟩)
  exact p.swap.completion (mem_filter.mp w).1 (by
    intro f k; rw [v] at k; obtain rfl := mem_singleton.mp k
    exact ⟨b,by simp,(mem_filter.mp w).2⟩)

end FracDenom.Triples
