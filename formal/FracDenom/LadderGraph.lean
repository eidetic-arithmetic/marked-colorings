/-
One external edge at each incidence. The vertex set stays fixed
across all spanning subgraphs of the original graph.
-/
import FracDenom.LadderCell

open Finset SimpleGraph
namespace FracDenom.Ladder
open Theta (Port Assigned Slots)

abbrev Site (D : ℕ) (V : Type) := V × Pin D

variable {D : ℕ} {V : Type} {G H : SimpleGraph V} {t : Slots V} {a b : V}

theorem size (D : ℕ) (V : Type) [Fintype V] : Fintype.card (Site D V) = order D*Fintype.card V := by
  rw [Fintype.card_prod,card,mul_comm]

theorem corner_inj (hd : 0 < D) : Function.Injective (corner D) := by
  intro i j h
  have hr := congrArg Pin.row h
  have hc := congrArg Pin.col h
  have h₁ : (right D 0).col = 2*D := (right_col (Nat.zero_le _)).trans (short D 0)
  have h₂ : (right D (6*D)).col = 2*D := (right_col le_rfl).trans (last D)
  fin_cases i <;> fin_cases j <;> first | rfl |
    simp [corner,left_row (Nat.zero_le _),right_row (Nat.zero_le _),left_row le_rfl,
      right_row le_rfl,left_col,h₁,h₂] at hr hc; omega

def net (D : ℕ) (G : SimpleGraph V) (t : Slots V) : SimpleGraph (Site D V) where
  Adj x y := (x.1 = y.1 ∧ (block D).Adj x.2 y.2) ∨
    (G.Adj x.1 y.1 ∧ x.2 = corner D (t x.1 y.1) ∧ y.2 = corner D (t y.1 x.1))
  symm := ⟨by
    rintro x y (⟨h,e⟩|⟨h,a,b⟩)
    · exact .inl ⟨h.symm,e.symm⟩
    · exact .inr ⟨h.symm,b,a⟩⟩
  loopless := ⟨by rintro x (⟨_,e⟩|⟨e,_⟩) <;> exact e.ne rfl⟩

def point (D : ℕ) (t : Slots V) (a b : V) : Site D V := (a,corner D (t a b))

def copy (D : ℕ) (G : SimpleGraph V) (t : Slots V) (v : V) : block D →g net D G t where
  toFun x := (v,x)
  map_rel' h := .inl ⟨rfl,h⟩

theorem local_iff {v : V} {i j : Pin D} : (net D G t).Adj (v,i) (v,j) ↔ (block D).Adj i j := by
  simp [net]

theorem point_iff : (net D G t).Adj (point D t a b) (point D t b a) ↔ G.Adj a b := by
  by_cases h : a = b
  · subst b; simp
  simp [net,point,h]

theorem net_mono (h : H ≤ G) : net D H t ≤ net D G t := by
  rintro x y (e|⟨e,he⟩)
  · exact .inl e
  · exact .inr ⟨h e,he⟩

theorem net_join (D : ℕ) (G : SimpleGraph V) (t : Slots V) (a b : V) :
    net D (G ⊔ edge a b) t = net D G t ⊔ edge (point D t a b) (point D t b a) := by
  apply le_antisymm
  · rintro ⟨x,i⟩ ⟨y,j⟩ (h|⟨h,hi,hj⟩)
    · exact .inl (.inl h)
    · change i = corner D (t x y) at hi
      change j = corner D (t y x) at hj
      subst i j
      rcases h with h|h
      · exact .inl (.inr ⟨h,rfl,rfl⟩)
      · have he := (edge_adj ..).mp h
        right
        apply (edge_adj ..).mpr
        exact ⟨by rcases he.1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [point],
          fun e => he.2 (congrArg Prod.fst e)⟩
  · apply sup_le (net_mono le_sup_left)
    intro x y h
    obtain ⟨hh,hne⟩ := (edge_adj ..).mp h
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact point_iff.mpr (.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,fun e => hne (by rw [e])⟩))
    · exact point_iff.mpr (.inr ((edge_adj ..).mpr ⟨Or.inr ⟨rfl,rfl⟩,fun e => hne (by rw [e])⟩))

end FracDenom.Ladder
