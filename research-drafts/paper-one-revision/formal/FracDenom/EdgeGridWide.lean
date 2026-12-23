/-
A gain above one is possible in just one row of each free support.
-/
import FracDenom.EdgeGridAround

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}
variable {I : Type} {Y : Finset I} {r s l : I} {T U : I → Finset (Finset V)}
variable [Fintype V]

theorem Free.split_of_gain (p : Free T) (n : 6 ≤ Fintype.card V) (k : e.card = 2)
    (q : 0 < gain T e r) : Split (T r) := by
  rcases cluster_or_split (T r) with g|g
  · by_cases l : e ∈ T r
    · have u : away T e r = ∅ := by
        rw [p.away_eq]
        exact eq_empty_iff_forall_notMem.mpr fun f hf =>
          (g l (mem_filter.mp hf).1).not_disjoint (mem_filter.mp hf).2
      simp [gain,u] at q
    have x : Cluster (away T e r) :=
      fun _ a _ b => g (box_sub T _ r a) (box_sub T _ r b)
    have y := x.cap (box_in T _ r)
    rw [rest_card k] at y
    simp only [gain,l,↓reduceIte,rate] at q
    omega
  exact g

theorem Free.split_else (p : Free T) (n : 6 ≤ Fintype.card V) (k : Split (T s))
    (d : r ≠ s) (e : Finset V) : gain T e r ≤ 1 := by
  unfold gain
  rw [p.away_eq]
  split
  next z =>
    rw [Nat.sub_zero]
    exact k.unique (fun _ g => p.edge g) (fun _ g => p.edge g) (p.cross d) z
  next =>
    have l := (k.bound (fun _ g => p.edge g) (fun _ g => p.edge g) (p.cross d)).1
    have := card_filter_le (T r) (Disjoint e ·)
    unfold rate
    omega

def Wide (T : I → Finset (Finset V)) (b : V) (r : I) :=
  ∃ v, v ≠ b ∧ 1 < gain T {b,v} r

theorem Free.unique (p : Free T) (n : 6 ≤ Fintype.card V)
    (w : Wide T b r) (k : Wide T b s) : r = s := by
  obtain ⟨u,_,m⟩ := w
  obtain ⟨v,y,l⟩ := k
  by_contra d
  exact m.not_ge (p.split_else n (p.split_of_gain n (card_pair y.symm) (by omega)) d _)

variable [Fintype I]

theorem Free.twice (p : Free T) (d : (pinned T b).card = 2) (v : V) (r : I) :
    away T {b,v} r ⊆ {pinned T b} := by
  rw [p.away_eq]
  intro f hf
  obtain ⟨i,m⟩ := mem_filter.mp hf
  exact mem_singleton.mpr (p.off_eq d i (disjoint_left.mp m (by simp)))

theorem Free.thin (p : Free T) (d : (pinned T b).card = 2) (r : I) :
    ¬Wide T b r := by
  rintro ⟨v,_,h⟩
  have k := card_le_card (p.twice d v r)
  rw [card_singleton] at k
  unfold gain at h
  omega

theorem Free.twice_unique (p : Free T) (n : 6 ≤ Fintype.card V) (d : (pinned T b).card = 2)
    (v : V) (q : 0 < gain T {b,v} r) (u : 0 < gain T {b,v} s) : r = s := by
  have k := card_le_card (p.twice d v s)
  rw [card_singleton] at k
  by_contra y
  unfold gain at u
  split at u
  next z =>
    have := p.no_gain z y
    omega
  unfold rate at u
  omega

end FracDenom.EdgeGrid
