/-
An additional path of n+1 edges with old ends a and b. The extra
vertices have indices 0 through n-1 and path positions 1 through n.
-/
import FracDenom.ThetaSurvive

open SimpleGraph
namespace FracDenom.Ear
open Theta

abbrev Vertex (V : Type) (n : ℕ) := V ⊕ Fin n
def old (V : Type) (n : ℕ) : V ↪ Vertex V n := ⟨Sum.inl,Sum.inl_injective⟩

variable {V : Type} {G H : SimpleGraph V} {a b x y : V} {i j n : ℕ}

def row (a b : V) (n i : ℕ) : Vertex V n :=
  if h : i = 0 then .inl a else if h' : i ≤ n then .inr ⟨i-1,by omega⟩ else .inl b

theorem start : row a b n 0 = .inl a := by simp [row]
theorem finish : row a b n (n+1) = .inl b := by simp [row]
theorem at_new (i : Fin n) : row a b n (i.val+1) = .inr i := by simp [row,i.isLt]
theorem at_interior (hi : 0 < i) (h : i ≤ n) :
    row a b n i = .inr ⟨i-1,by omega⟩ := by simp [row,hi.ne',h]

theorem unique (hab : a ≠ b) (hi : i ≤ n+1) (hj : j ≤ n+1)
    (e : row a b n i = row a b n j) : i = j := by
  unfold row at e
  split_ifs at e <;> first | omega |
    simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.mk.injEq] at e
  all_goals first | exact (hab e).elim | exact (hab e.symm).elim | omega

theorem old_row (hi : i ≤ n+1) (h : row a b n i = .inl x) :
    (i = 0 ∧ a = x) ∨ (i = n+1 ∧ b = x) := by
  unfold row at h
  split_ifs at h <;> simp only [Sum.inl.injEq] at h
  · exact Or.inl ⟨by omega,h⟩
  · exact Or.inr ⟨by omega,h⟩

theorem new_row {k : Fin n} (h : row a b n i = .inr k) : i = k.val+1 := by
  unfold row at h
  split_ifs at h; simp only [Sum.inr.injEq] at h
  subst k; simp; omega

def graph (G : SimpleGraph V) (a b : V) (n : ℕ) : SimpleGraph (Vertex V n) where
  Adj x y := (G.map (old V n)).Adj x y ∨
    (x ≠ y ∧ ∃ i ≤ n, Ends x y (row a b n i) (row a b n (i+1)))
  symm := ⟨by
    rintro x y (e|⟨e,i,hi,h⟩)
    · exact .inl e.symm
    · exact .inr ⟨e.symm,i,hi,h.reverse⟩⟩
  loopless := ⟨by rintro x (h|⟨h,_⟩); exact h.ne rfl; exact h rfl⟩

variable {p q : Vertex V n}

theorem joined (hab : a ≠ b) (G : SimpleGraph V) (hi : i ≤ n) :
    (graph G a b n).Adj (row a b n i) (row a b n (i+1)) :=
  Or.inr ⟨fun e => (Nat.ne_of_lt (Nat.lt_succ_self _))
    (unique hab (by omega) (by omega) e),i,hi,Or.inl ⟨rfl,rfl⟩⟩

theorem kinds (e : (graph G a b n).Adj p q) :
    (∃ x y : V, G.Adj x y ∧ p = .inl x ∧ q = .inl y) ∨
    ∃ i ≤ n, Ends p q (row a b n i) (row a b n (i+1)) := by
  rcases e with e|e
  · obtain ⟨x,y,he,rfl,rfl⟩ := (map_adj ..).mp e
    exact Or.inl ⟨x,y,he,rfl,rfl⟩
  · exact Or.inr e.2

def includeOld (G : SimpleGraph V) (a b : V) (n : ℕ) : G →g graph G a b n :=
  ⟨Sum.inl,fun e => .inl ((map_adj ..).mpr ⟨_,_,e,rfl,rfl⟩)⟩

theorem old_iff (hn : 0 < n) :
    (graph G a b n).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  refine ⟨fun h => ?_,fun h => (includeOld G a b n).map_adj h⟩
  rcases kinds h with ⟨u,v,e,hu,hv⟩|⟨i,hi,he⟩
  · exact (Sum.inl.inj hu).symm ▸ (Sum.inl.inj hv).symm ▸ e
  · rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
    · have := old_row (by omega) ha.symm
      have := old_row (by omega) hb.symm
      omega
    · have := old_row (by omega) ha.symm
      have := old_row (by omega) hb.symm
      omega

theorem graph_join (G : SimpleGraph V) (a b : V) (n : ℕ) (hxy : x ≠ y) :
    graph (G ⊔ edge x y) a b n = graph G a b n ⊔ edge (.inl x) (.inl y) := by
  ext p q
  simp only [graph,sup_adj,map_sup_edge G (old V n) hxy]
  change ((G.map (old V n)).Adj p q ∨ (edge (.inl x) (.inl y)).Adj p q) ∨ _ ↔ _
  exact or_right_comm

end FracDenom.Ear
