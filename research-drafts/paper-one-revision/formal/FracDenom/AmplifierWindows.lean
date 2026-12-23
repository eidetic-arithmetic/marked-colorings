/-
Finite interval witnesses for concatenating path decompositions.
-/
import FracDenom.AmplifierChain
import FracDenom.SeamList

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
variable {l k w : ℕ}

def Last (G : SimpleGraph V) (a b : V) (w : ℕ) :=
  ∃ l, ∃ d : Line G l w, d.Ends a b

def Segment (H : SimpleGraph (Face n)) (x y : Face n) (w : ℕ) :=
  ∃ l, ∃ d : Line H l w, (0 ∈ d.bag 0 ∧ 1 ∈ d.bag 0) ∧ d.Ends x y

theorem Last.path (h : Last G a b w) : PathwidthLE (G ⊔ edge a b) w := by
  obtain ⟨_,d,he⟩ := h
  exact d.finish he

theorem Last.insert (h : Last G a b w) (e : a ≠ b) (s : Segment H x y w) :
    Last (graph G e H) (link e n x) (link e n y) w := by
  obtain ⟨_,d,he⟩ := h
  obtain ⟨_,c,hc,ht⟩ := s
  exact ⟨_,d.chain e he c hc ht⟩

def windows (r : Face n → ℕ × ℕ) (i : ℕ) :=
  univ.filter fun u => (r u).1 ≤ i ∧ i ≤ (r u).2

theorem segment_of_windows (r : Face n → ℕ × ℕ) (l : ℕ)
    {E : List (Face n × Face n)} {hn : ∀ v, (v,v) ∉ E}
    (hv : ∀ u, (r u).1 ≤ (r u).2 ∧ (r u).2 ≤ l)
    (hw : ∀ i : Fin (l+1), #(windows r i.val) ≤ w + 1)
    (he : ∀ p ∈ E, (r p.1).1 ≤ (r p.2).2 ∧ (r p.2).1 ≤ (r p.1).2)
    (h0 : (r 0).1 = 0 ∧ (r 1).1 = 0)
    (hl : (r x).2 = l ∧ (r y).2 = l) :
    Segment (drawing E hn) x y w := by
  have hm (i u) : u ∈ windows r i ↔ (r u).1 ≤ i ∧ i ≤ (r u).2 := by simp [windows]
  refine ⟨l,⟨windows r,fun i hi => hw ⟨i,by omega⟩,?_,?_⟩,?_,?_⟩
  · intro u v e
    have z : (r u).1 ≤ (r v).2 ∧ (r v).1 ≤ (r u).2 := by
      rcases e with rfl|h|h
      · exact ⟨(hv _).1,(hv _).1⟩
      · exact he (u,v) h
      · exact (he (v,u) h).symm
    have := hv u
    have := hv v
    exact ⟨max (r u).1 (r v).1,by omega,(hm ..).mpr (by omega),(hm ..).mpr (by omega)⟩
  · intro u i j t hij hjt _ hi ht
    rw [hm] at hi ht ⊢
    omega
  · change 0 ∈ windows r 0 ∧ 1 ∈ windows r 0
    rw [hm,hm]
    omega
  · change x ∈ windows r l ∧ y ∈ windows r l
    rw [hm,hm]
    have := hv x
    have := hv y
    omega

end FracDenom.Amplifier
