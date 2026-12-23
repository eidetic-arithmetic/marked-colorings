/-
A subcubic replacement with four outside ports. The three paths
between hubs have lengths four, four, and five. The port order
around the outer eight-cycle is 0,1,2,3.
-/
import FracDenom.TwoSpan
import FracDenom.GirthPorts

open Finset SimpleGraph
namespace FracDenom.Theta

abbrev Pin := Fin 12
abbrev Port := Fin 4
abbrev Site (V : Type) := V × Pin
abbrev Slots (V : Type) := V → V → Port

def pin (p : Port) : Pin := ⟨p.val,by omega⟩

theorem pin_inj : Function.Injective pin := fun _ _ e => Fin.ext (congrArg (@Fin.val 12) e)

/-- False is the side of hub 4 and true the side of hub 5. -/
def side (p : Port) : Bool := decide (p = 1 ∨ p = 2)

def ed : List (Pin × Pin) :=
  [(4,0),(0,6),(6,1),(1,5),(4,3),(3,7),(7,2),(2,5),
   (4,8),(8,9),(9,10),(10,11),(11,5)]

def joins (x y : Pin) : Prop := (x,y) ∈ ed ∨ (y,x) ∈ ed

instance (x y : Pin) : Decidable (joins x y) := by unfold joins; infer_instance

def block : SimpleGraph Pin where
  Adj := joins
  symm := ⟨fun _ _ e => e.symm⟩
  loopless := ⟨by show ∀ x, ¬ joins x x; decide⟩

instance : DecidableRel block.Adj := fun x y => inferInstanceAs (Decidable (joins x y))


theorem localize {R : Pin → Pin → Prop} (h : ∀ x y, R x y → R y x)
    (e : ∀ b ∈ ed, R b.1 b.2) {x y : Pin} (a : block.Adj x y) : R x y := by
  rcases a with a|a
  · exact e (x,y) a
  · exact h y x (e (y,x) a)

theorem pin_free (x y : Port) : ¬ block.Adj (pin x) (pin y) := by revert x y; decide

variable {V : Type} {G H : SimpleGraph V} {t : Slots V} {a b : V}

def Assigned (G : SimpleGraph V) (t : Slots V) : Prop :=
  ∀ v u w, G.Adj v u → G.Adj v w → t v u = t v w → u = w

theorem Assigned.mono (h : Assigned G t) (e : H ≤ G) : Assigned H t :=
  fun v u w a b => h v u w (e a) (e b)

def net (G : SimpleGraph V) (t : Slots V) : SimpleGraph (Site V) where
  Adj x y := (x.1 = y.1 ∧ block.Adj x.2 y.2) ∨
    (G.Adj x.1 y.1 ∧ x.2 = pin (t x.1 y.1) ∧ y.2 = pin (t y.1 x.1))
  symm := ⟨by
    rintro x y (⟨h,e⟩|⟨h,a,b⟩)
    · exact .inl ⟨h.symm,e.symm⟩
    · exact .inr ⟨h.symm,b,a⟩⟩
  loopless := ⟨by rintro x (⟨_,e⟩|⟨e,_⟩) <;> exact e.ne rfl⟩

def point (t : Slots V) (a b : V) : Site V := (a,pin (t a b))

def copy (G : SimpleGraph V) (t : Slots V) (v : V) : block →g net G t where
  toFun x := (v,x)
  map_rel' h := .inl ⟨rfl,h⟩

theorem local_iff {v : V} {i j : Pin} : (net G t).Adj (v,i) (v,j) ↔ block.Adj i j := by
  simp [net]

theorem point_iff : (net G t).Adj (point t a b) (point t b a) ↔ G.Adj a b := by
  simp [net,point,pin_free]

theorem net_mono (h : H ≤ G) : net H t ≤ net G t := by
  rintro x y (e|⟨e,he⟩)
  · exact .inl e
  · exact .inr ⟨h e,he⟩

theorem net_join (G : SimpleGraph V) (t : Slots V) (a b : V) :
    net (G ⊔ edge a b) t = net G t ⊔ edge (point t a b) (point t b a) := by
  apply le_antisymm
  · rintro ⟨x,i⟩ ⟨y,j⟩ (h|⟨h,hi,hj⟩)
    · exact .inl (.inl h)
    · change i = pin (t x y) at hi
      change j = pin (t y x) at hj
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

end FracDenom.Theta
