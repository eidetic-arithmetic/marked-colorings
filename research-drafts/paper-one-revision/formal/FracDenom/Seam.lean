/-
Insert a graph along a pair. Vertices 0 and 1 of the inserted
graph are identified with the old pair. The other vertices are new.
-/
import FracDenom.EarGraph
import FracDenom.ExcessLine

open SimpleGraph
namespace FracDenom.Seam

abbrev Face (n : ℕ) := Fin (n+2)
abbrev Plus (V : Type) (n : ℕ) := V ⊕ Fin n

variable {V : Type} {n : ℕ} {G : SimpleGraph V} {H : SimpleGraph (Face n)}
    {a b : V}

def index (i : Fin n) : Face n := i.succ.succ

def old (V : Type) (n : ℕ) : V ↪ Plus V n := Ear.old V n

def loc (a b : V) (n : ℕ) (i : Face n) : Plus V n :=
  Fin.cases (.inl a) (fun j => Fin.cases (.inl b) Sum.inr j) i

@[simp] theorem loc0 (a b : V) (n : ℕ) : loc a b n 0 = .inl a := rfl
@[simp] theorem loc1 (a b : V) (n : ℕ) : loc a b n 1 = .inl b := rfl
@[simp] theorem locnew (a b : V) (i : Fin n) : loc a b n (index i) = .inr i := rfl

theorem trichotomy (i : Face n) : i = 0 ∨ i = 1 ∨ ∃ j, i = index j := by
  refine Fin.cases (.inl rfl) (fun j => .inr ?_) i
  exact Fin.cases (.inl rfl) (fun z => .inr ⟨z,rfl⟩) j

def link (e : a ≠ b) (n : ℕ) : Face n ↪ Plus V n where
  toFun := loc a b n
  inj' := by
    intro x y h
    rcases trichotomy x with rfl|rfl|⟨i,rfl⟩ <;>
      rcases trichotomy y with rfl|rfl|⟨j,rfl⟩ <;> simp [e,e.symm] at h ⊢
    exact congrArg index h

variable {e : a ≠ b}

@[simp] theorem zero : link e n 0 = .inl a := rfl
@[simp] theorem one : link e n 1 = .inl b := rfl
@[simp] theorem new (i : Fin n) : link e n (index i) = .inr i := rfl
@[simp] theorem old_val (x : V) : old V n x = .inl x := rfl

theorem overlap {i : Face n} {x : V} (h : link e n i = .inl x) :
    i = 0 ∧ a = x ∨ i = 1 ∧ b = x := by
  rcases trichotomy i with rfl|rfl|⟨j,rfl⟩
  · exact .inl ⟨rfl,Sum.inl.inj h⟩
  · exact .inr ⟨rfl,Sum.inl.inj h⟩
  · simp at h

def graph (G : SimpleGraph V) (e : a ≠ b) (H : SimpleGraph (Face n)) :
    SimpleGraph (Plus V n) := G.map (old V n) ⊔ H.map (link e n)

theorem from_left (e : a ≠ b) (H : SimpleGraph (Face n)) {x y : V} (h : G.Adj x y) :
    (graph G e H).Adj (.inl x) (.inl y) :=
  .inl ((map_adj ..).mpr ⟨x,y,h,rfl,rfl⟩)

theorem from_right (G : SimpleGraph V) (e : a ≠ b) {x y : Face n} (h : H.Adj x y) :
    (graph G e H).Adj (link e n x) (link e n y) :=
  .inr ((map_adj ..).mpr ⟨x,y,h,rfl,rfl⟩)

theorem choices {x y : Plus V n} (h : (graph G e H).Adj x y) :
    (∃ i j, G.Adj i j ∧ Sum.inl i = x ∧ Sum.inl j = y) ∨
    (∃ i j, H.Adj i j ∧ link e n i = x ∧ link e n j = y) :=
  h.imp (map_adj ..).mp (map_adj ..).mp

theorem at_new {i j : Face n} (h : (graph G e H).Adj (link e n i) (link e n j))
    (hi : i ≠ 0) (hi' : i ≠ 1) : H.Adj i j := by
  rcases choices h with ⟨_,_,_,hx,_⟩|⟨u,v,he,hx,hy⟩
  · exact ((overlap hx.symm).elim (fun t => hi t.1) (fun t => hi' t.1)).elim
  · rwa [← (link e n).injective hx,← (link e n).injective hy]

theorem plus_edge (G : SimpleGraph V) (e : a ≠ b) (H : SimpleGraph (Face n))
    {i j : Face n} (h : i ≠ j) :
    graph G e (H ⊔ edge i j) =
      graph G e H ⊔ edge (link e n i) (link e n j) := by
  rw [graph,graph,map_sup_edge _ _ h,sup_assoc]

theorem mono (G : SimpleGraph V) (e : a ≠ b) {K : SimpleGraph (Face n)} (h : H ≤ K) :
    graph G e H ≤ graph G e K := by
  intro x y hxy
  rcases choices hxy with ⟨_,_,h,rfl,rfl⟩|⟨_,_,h',rfl,rfl⟩
  · exact from_left _ _ h
  · exact from_right _ _ (h h')

variable {X : Type}

def paste (F : V → X) (R : Face n → X) : Plus V n → X
  | .inl x => F x
  | .inr i => R (index i)

@[simp] theorem paste_left (F : V → X) (R : Face n → X) (x : V) :
    paste F R (.inl x) = F x := rfl

theorem paste_right {F : V → X} {R : Face n → X} (e : a ≠ b)
    (ha : F a = R 0) (hb : F b = R 1) (i : Face n) :
    paste F R (link e n i) = R i := by
  rcases trichotomy i with rfl|rfl|⟨j,rfl⟩
  · exact ha
  · exact hb
  · rfl

def Valid {U : Type} (G : SimpleGraph U) (R : X → X → Prop) (F : U → X) :=
  ∀ ⦃x y⦄, G.Adj x y → R (F x) (F y)

variable {R : X → X → Prop}

theorem left {F : Plus V n → X} (h : Valid (graph G e H) R F) :
    Valid G R (fun x => F (.inl x)) := fun _ _ g => h (from_left e H g)

theorem right {F : Plus V n → X} (h : Valid (graph G e H) R F) :
    Valid H R (fun x => F (link e n x)) := fun _ _ g => h (from_right G e g)

theorem join {F : V → X} {T : Face n → X} (e : a ≠ b) (ha : F a = T 0)
    (hb : F b = T 1) (hf : Valid G R F) (ht : Valid H R T) :
    Valid (graph G e H) R (paste F T) := by
  intro x y hz
  rcases choices hz with ⟨_,_,h,rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩
  · exact hf h
  rw [paste_right e ha hb,paste_right e ha hb]
  exact ht h

end FracDenom.Seam
