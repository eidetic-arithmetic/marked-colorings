/-
Occupied squares may be far apart. Their coordinates are given on two
axes. Closure says that the intersection of two lines reaching across
each other is occupied. Only the geometry uses this condition.
-/
import FracDenom.BoardLift

namespace FracDenom.Board

structure Layout (S : Type) where
  key : Bool → S → ℕ
  inj : ∀ d u v, key d u = key d v → key (!d) u = key (!d) v → u = v
  closed : ∀ d u v x y, key (!d) u = key (!d) v → key d x = key d y →
    key d u < key d x → key d x < key d v →
    key (!d) x < key (!d) u → key (!d) u < key (!d) y →
    ∃ w, key d w = key d x ∧ key (!d) w = key (!d) u

namespace Layout
open Tile
variable {S : Type} (A : Layout S)

structure Next (d : Bool) (u v : S) : Prop where
  same : A.key (!d) u = A.key (!d) v
  lt : A.key d u < A.key d v
  gap : ∀ w, A.key (!d) w = A.key (!d) u → A.key d u < A.key d w → A.key d w < A.key d v → False

variable {A} {d : Bool} {u v w : S}

lemma Next.ne (h : A.Next d u v) : u ≠ v := fun e => (congrArg (A.key d) e).not_lt h.lt

lemma Next.unique (h : A.Next d u v) (g : A.Next d u w) : v = w := by
  apply A.inj d _ _ _ (h.same.symm.trans g.same)
  rcases lt_trichotomy (A.key d v) (A.key d w) with e | e | e
  · exact (g.gap v h.same.symm h.lt e).elim
  · exact e
  · exact (h.gap w g.same.symm g.lt e).elim

lemma Next.unique' (h : A.Next d u v) (g : A.Next d w v) : u = w := by
  apply A.inj d _ _ _ (h.same.trans g.same.symm)
  rcases lt_trichotomy (A.key d u) (A.key d w) with e | e | e
  · exact (h.gap w (g.same.trans h.same.symm) e g.lt).elim
  · exact e
  · exact (g.gap u (h.same.trans g.same.symm) e h.lt).elim

/-- Equality along consecutive links transmits a signal along a whole line,
even if some sites are absent. -/
theorem line {T : Type} (f : S → T) (h : ∀ x y, A.Next d x y → f x = f y)
    (huv : A.key (!d) u = A.key (!d) v) : f u = f v := by
  suffices aux : ∀ n x y, A.key d y - A.key d x = n → A.key (!d) x = A.key (!d) y →
      A.key d x ≤ A.key d y → f x = f y by
    rcases le_total (A.key d u) (A.key d v) with e | e
    · exact aux _ u v rfl huv e
    · exact (aux _ v u rfl huv.symm e).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hd hl hle
    rcases hle.eq_or_lt with e | e
    · exact congrArg f (A.inj d _ _ e hl)
    by_cases hn : A.Next d x y
    · exact h _ _ hn
    have hr : ∃ z, A.key (!d) z = A.key (!d) x ∧
        A.key d x < A.key d z ∧ A.key d z < A.key d y := by
      by_contra! hn'
      exact hn ⟨hl, e, fun z hz ha hb => (hn' z hz ha).not_gt hb⟩
    obtain ⟨z,hz,ha,hb⟩ := hr
    exact (ih (A.key d z - A.key d x) (by omega) x z rfl hz.symm ha.le).trans
      (ih (A.key d y - A.key d z) (by omega) z y rfl (hz.trans hl) hb.le)

variable (A) (o : S → Op)

def Local (x y : S × Pin) : Prop :=
  x.1 = y.1 ∧ (Tile.graph (o x.1)).Adj x.2 y.2

def Out (x y : S × Pin) : Prop :=
  ∃ d i, A.Next d x.1 y.1 ∧ x.2 = pin d true i ∧ y.2 = pin d false i

def Across (x y : S × Pin) : Prop :=
  A.Out x y ∨ A.Out y x

def graph : SimpleGraph (S × Pin) where
  Adj x y := Local o x y ∨ A.Across x y
  symm := ⟨by
    rintro x y (⟨h,e⟩ | h)
    · exact Or.inl ⟨h.symm, by rw [← h]; exact e.symm⟩
    · exact Or.inr h.symm⟩
  loopless := ⟨by
    rintro x (h | h)
    · exact h.2.ne rfl
    · have aux : ¬ A.Out x x := fun ⟨_,_,hn,_⟩ => hn.ne rfl
      exact h.elim aux aux⟩

theorem local_adj (w : S) {x y : Pin} (h : (Tile.graph (o w)).Adj x y) :
    (A.graph o).Adj (w,x) (w,y) := Or.inl ⟨rfl,h⟩

theorem link_adj (h : A.Next d u v) (i : Fin 2) :
    (A.graph o).Adj (u,pin d true i) (v,pin d false i) :=
  Or.inr (Or.inl ⟨d,i,h,rfl,rfl⟩)

theorem triangular (w : S) (d : Bool) : TriangleAt (A.graph o) (w,send d) := by
  obtain ⟨x,y,h1,h2,h3⟩ := Tile.triangular (o w) d
  exact ⟨(w,x),(w,y),A.local_adj o w h1,A.local_adj o w h2,A.local_adj o w h3⟩

variable {A} {x y z : S × Pin}

lemma Out.unique (h : A.Out x y) (g : A.Out x z) : y = z := by
  obtain ⟨d,i,hy,hx,ey⟩ := h
  obtain ⟨e,j,hz,hw,ez⟩ := g
  obtain ⟨rfl,_,rfl⟩ := pin_inj (hx.symm.trans hw)
  exact Prod.ext (hy.unique hz) (ey.trans ez.symm)

lemma Out.unique' (h : A.Out y x) (g : A.Out z x) : y = z := by
  obtain ⟨d,i,hy,ey,hx⟩ := h
  obtain ⟨e,j,hz,ez,hw⟩ := g
  obtain ⟨rfl,_,rfl⟩ := pin_inj (hx.symm.trans hw)
  exact Prod.ext (hy.unique' hz) (ey.trans ez.symm)

lemma Out.no_return (h : A.Out x y) (g : A.Out z x) : False := by
  obtain ⟨d,i,_,hx,_⟩ := h
  obtain ⟨e,j,_,_,hw⟩ := g
  exact Bool.noConfusion (pin_inj (hx.symm.trans hw)).2.1

lemma Across.unique (h : A.Across x y) (g : A.Across x z) : y = z := by
  rcases h with h | h <;> rcases g with g | g
  · exact h.unique g
  · exact (h.no_return g).elim
  · exact (g.no_return h).elim
  · exact h.unique' g

variable (A)

lemma degree_bound (x : S × Pin) :
    ((A.graph o).neighborSet x).ncard ≤
    ((Tile.graph (o x.1)).neighborSet x.2).ncard + (Set.ofPred (A.Across x)).ncard := by
  let U := (Tile.graph (o x.1)).neighborSet x.2
  have sub : (A.graph o).neighborSet x ⊆ Prod.mk x.1 '' U ∪ Set.ofPred (A.Across x) := by
    rintro y (h | h)
    · exact Or.inl ⟨y.2,h.2,Prod.ext h.1 rfl⟩
    · exact Or.inr h
  have fin : (Set.ofPred (A.Across x)).Finite :=
    Set.Subsingleton.finite fun _ hy _ hz => Across.unique hy hz
  refine (Set.ncard_le_ncard sub (((Set.toFinite U).image _).union fin)).trans ?_
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_right
    (Set.ncard_image_le (Set.toFinite U)) _)

theorem port_degree (w : S) (d side : Bool) (i : Fin 2) :
    ((A.graph o).neighborSet (w,pin d side i)).ncard ≤ 3 := by
  have h : (Set.ofPred (A.Across (w,pin d side i))).ncard ≤ 1 := by
    have hs : (Set.ofPred (A.Across (w,pin d side i))).Subsingleton :=
      fun _ hy _ hz => Across.unique hy hz
    let _ := hs.finite.fintype
    exact Set.ncard_le_one_iff_subsingleton.mpr hs
  exact (A.degree_bound o _).trans (Nat.add_le_add (Tile.port_degree (o w) d side i) h)

theorem degree : DegLE (A.graph o) 4 := by
  rintro ⟨w,u⟩
  by_cases h : ∃ z, A.Across (w,u) z
  · obtain ⟨z,h⟩ := h
    rcases h with ⟨d,i,_,hu,_⟩ | ⟨d,i,_,_,hu⟩ <;> change u = _ at hu <;>
      subst u <;> exact (A.port_degree o _ _ _ _).trans (by decide)
  have he : Set.ofPred (A.Across (w,u)) = ∅ := Set.eq_empty_of_forall_notMem fun z hz => h ⟨z,hz⟩
  refine (A.degree_bound o _).trans ?_
  rw [he, Set.ncard_empty, add_zero]
  exact Tile.degree _ _

end Layout
end FracDenom.Board
