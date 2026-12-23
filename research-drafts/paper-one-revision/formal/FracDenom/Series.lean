/-
A vertex sum for two graphs in series. The two inclusion maps meet at a
single point. Every other vertex keeps its degree bound, so long chains
can be formed without accumulating degree at either end.
-/
import FracDenom.Fold
import FracDenom.Split

open SimpleGraph
namespace FracDenom.Series

variable {V W Ω : Type} {s d e : ℕ}

abbrev Vertex (V : Type) {W : Type} (b : W) := V ⊕ {w : W // w ≠ b}

def left (V : Type) {W : Type} (b : W) : V ↪ Vertex V b :=
  ⟨Sum.inl, Sum.inl_injective⟩

variable [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W)

def right : W ↪ Vertex V b where
  toFun w := if h : w = b then Sum.inl a else Sum.inr ⟨w,h⟩
  inj' := by
    intro x y hx
    by_cases ex : x = b <;> by_cases ey : y = b <;> simp_all

@[simp] theorem meet : right a b b = left V b a := by simp [right,left]

theorem apart {x : V} {w : W} (h : w ≠ b) : left V b x ≠ right a b w := by
  simp [left,right,h]

def graph := G.map (left V b) ⊔ H.map (right a b)

def one : G →g graph G H a b := ⟨left V b,fun e => Or.inl (map_adj_apply.mpr e)⟩

def two : H →g graph G H a b := ⟨right a b,fun e => Or.inr (map_adj_apply.mpr e)⟩

theorem cover (v : Vertex V b) :
    (∃ x, left V b x = v) ∨ (∃ y, right a b y = v) := by
  cases v with
  | inl x => exact Or.inl ⟨x,rfl⟩
  | inr y => exact Or.inr ⟨y,by simp [right,y.property]⟩

theorem connected (hg : G.Connected) (hh : H.Connected) : (graph G H a b).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨left V b a,fun v => ?_⟩
  rcases cover a b v with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact Reachable.map (one G H a b) (hg a x)
  · rw [← meet a b]
    exact Reachable.map (two G H a b) (hh b y)

variable {G H a b}

theorem right_nbr {w : W} (hw : w ≠ b) :
    (graph G H a b).neighborSet (right a b w) =
      right a b '' H.neighborSet w := by
  rw [← neighborSet_map]
  ext x
  change (_ ∨ _) ↔ _
  refine ⟨fun e => e.elim (fun h => ?_) id,Or.inr⟩
  obtain ⟨y,z,_,hy,_⟩ := (map_adj (left V b) _ _ _).mp h
  exact (apart a b hw hy).elim

theorem left_nbr {v : V} (hv : v ≠ a) :
    (graph G H a b).neighborSet (left V b v) =
      left V b '' G.neighborSet v := by
  rw [← neighborSet_map]
  ext x
  change (_ ∨ _) ↔ _
  refine ⟨fun e => e.elim id (fun h => ?_),Or.inl⟩
  obtain ⟨y,z,_,hy,_⟩ := (map_adj (right a b) _ _ _).mp h
  by_cases h : y = b
  · rw [h,meet] at hy
    exact (hv ((left V b).injective hy).symm).elim
  · exact (apart a b h hy.symm).elim

theorem degree [Finite V] [Finite W] (hg : DegLE G d) (hh : DegLE H d)
    (ha : (G.neighborSet a).ncard + (H.neighborSet b).ncard ≤ d) :
    DegLE (graph G H a b) d := by
  have j : ((graph G H a b).neighborSet (left V b a)).ncard ≤ d := by
    have h : (graph G H a b).neighborSet (left V b a) =
        (G.map (left V b)).neighborSet (left V b a) ∪
        (H.map (right a b)).neighborSet (right a b b) := by rw [meet]; rfl
    rw [h,neighborSet_map,neighborSet_map]
    exact (Set.ncard_union_le _ _).trans
      ((Nat.add_le_add Set.ncard_image_le Set.ncard_image_le).trans ha)
  intro v
  rcases cover a b v with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · by_cases hx : x = a
    · exact hx ▸ j
    · rw [left_nbr hx]
      exact le_trans Set.ncard_image_le (hg x)
  · by_cases hy : y = b
    · rw [hy,meet]; exact j
    · rw [right_nbr hy]
      exact le_trans Set.ncard_image_le (hh y)

theorem order [Fintype V] [Fintype W] (b : W) :
    Fintype.card (Vertex V b) + 1 = Fintype.card V + Fintype.card W := by
  rw [Fintype.card_sum,Nat.add_assoc]
  congr 1
  rw [Fintype.card_subtype_compl (fun w => w = b)]
  have := Fintype.card_pos_iff.mpr (show Nonempty W from ⟨b⟩)
  simp only [Fintype.card_subtype_eq]
  omega

theorem combine (f : Fold G Ω s) (g : Fold H Ω s) (h : f.colors a = g.colors b) :
    ∃ u : Fold (graph G H a b) Ω s,
      (∀ x, u.colors (left V b x) = f.colors x) ∧
      (∀ y, u.colors (right a b y) = g.colors y) := by
  let C : Vertex V b → Finset Ω := Sum.elim f.colors fun y => g.colors y
  have hl (x) : C (left V b x) = f.colors x := rfl
  have hr (y) : C (right a b y) = g.colors y := by
    by_cases e : y = b
    · subst y; rw [meet,hl,h]
    · simp [right,C,e]
  refine ⟨⟨C,?_,?_⟩,hl,hr⟩
  · intro v
    rcases cover a b v with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · rw [hl,f.size]
    · rw [hr,g.size]
  · intro x y e
    rcases e with l|r
    · obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj (left V b) _ _ _).mp l
      rw [hl,hl]
      exact f.separate e
    · obtain ⟨u,v,e,rfl,rfl⟩ := (map_adj (right a b) _ _ _).mp r
      rw [hr,hr]
      exact g.separate e

end FracDenom.Series
