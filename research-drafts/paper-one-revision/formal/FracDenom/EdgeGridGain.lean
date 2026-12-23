/-
Extra incidences in one row after weighting a specified edge.
-/
import FracDenom.EdgeGridRepeat

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}
variable [Fintype V]

noncomputable def rate (V : Type) [Fintype V] := Fintype.card V - 3

noncomputable def away (T : I → Finset (Finset V)) (e : Finset V) (r : I) :=
  box T (univ \ e) r

noncomputable def gain (T : I → Finset (Finset V)) (e : Finset V) (r : I) :=
  (away T e r).card - if e ∈ T r then 0 else rate V

theorem rest_card (k : e.card = 2) :
    ((univ : Finset V) \ e).card = Fintype.card V - 2 := by
  rw [card_sdiff_of_subset (subset_univ _),k,card_univ]

theorem Free.away_eq (p : Free T) (e : Finset V) (r : I) :
    away T e r = (T r).filter (Disjoint e ·) := by
  ext f
  simp only [away,box,mem_inter,mem_powersetCard,mem_filter]
  refine and_congr_right fun hf => ?_
  simp [p.edge hf,Finset.subset_iff,disjoint_right]

theorem Free.none (p : Free T) (h : e ∈ T s) (n : r ≠ s) : away T e r = ∅ := by
  rw [p.away_eq]
  apply eq_empty_iff_forall_notMem.mpr
  intro f k
  obtain ⟨g,d⟩ := mem_filter.mp k
  exact (p.cross n g h).not_disjoint d.symm

theorem Free.no_gain (p : Free T) (h : e ∈ T s) (n : r ≠ s) :
    gain T e r = 0 := by simp [gain,p.none h n]

theorem Free.fixed_zero [Fintype I] (p : Free T) (h : Fixed T e) (r : I) :
    gain T e r = 0 := by
  obtain ⟨s,n,m⟩ := h.other r
  exact p.no_gain m n.symm

theorem Free.there (p : Free T) (h : e ∈ T r) :
    gain T e r ≤ rate V := by
  obtain ⟨s,n,f,k⟩ := p.row r
  obtain ⟨a,l,m⟩ := p.cross n.symm h k
  have g := meet_out (box_in T (univ \ e) r) (p.edge k) m (by simp [l])
    (fun _ q => p.cross n.symm (box_sub T _ r q) k)
  rw [rest_card (p.edge h)] at g
  simp only [gain,away,h,↓reduceIte,Nat.sub_zero,rate]
  omega

theorem Free.absent (p : Free T) (hv : 6 ≤ Fintype.card V)
    (k : e.card = 2) (q : e ∉ T r) : gain T e r < rate V := by
  have g := p.row_bound (S:=univ \ e) (by rw [rest_card k]; omega) r
  rw [rest_card k] at g
  simp only [gain,away,q,↓reduceIte,rate]
  omega

theorem Free.gain_le (p : Free T) (hv : 6 ≤ Fintype.card V)
    (k : e.card = 2) (r : I) : gain T e r ≤ rate V := by
  by_cases q : e ∈ T r
  · exact p.there q
  exact (p.absent hv k q).le

end FracDenom.EdgeGrid
