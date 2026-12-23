/-
A cone with even paths to its apex and odd paths on the
old edges. Each half-length can be chosen independently.
-/
import FracDenom.RoadLift

open SimpleGraph
namespace FracDenom.Spokes
open Excess
open Ladder (Trip)
noncomputable section

variable {V Ω : Type} {G : SimpleGraph V} {m b k d : ℕ}

abbrev Route (G : SimpleGraph V) := V ⊕ G.edgeSet

def roads (G : SimpleGraph V) (m b : ℕ) : Roads (Option V) (Route G) where
  src := Sum.elim some fun e => some (Stretch.left e)
  dst := Sum.elim (fun _ => none) fun e => some (Stretch.right e)
  num := Sum.elim (fun _ => 2*m-1) (fun _ => 2*b)
  ne := by
    rintro (i|e)
    · simp
    exact fun h => (Stretch.edge e).ne (Option.some.inj h)

abbrev Site (G : SimpleGraph V) (m b : ℕ) := (roads G m b).Site
abbrev graph (G : SimpleGraph V) (m b : ℕ) := (roads G m b).graph

def hub : Site G m b := .inl none
def old (v : V) : Site G m b := .inl (some v)

theorem spoke (hm : 0 < m) (i : V) : (roads G m b).len (.inl i) = 2*m := by
  change 2*m-1+1 = 2*m; omega

theorem rim (e : G.edgeSet) : (roads G m b).len (.inr e) = 2*b+1 := rfl

theorem size [Fintype V] [Fintype G.edgeSet] (b : ℕ) (hm : 0 < m) :
    Fintype.card (Site G m b) =
      1+2*m*Fintype.card V+2*b*G.edgeFinset.card := by
  rw [Roads.size,Fintype.card_option,Fintype.sum_sum_type]
  change _ + ((∑ _i : V, (2*m-1)) + ∑ _e : G.edgeSet, 2*b) = _
  rw [edgeFinset_card]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have he : Fintype.card V+Fintype.card V*(2*m-1) = Fintype.card V*(2*m) := by
    have h := congrArg (fun x => Fintype.card V*x) (show 1+(2*m-1) = 2*m by omega)
    simpa [mul_add] using h
  rw [mul_comm (2*m),mul_comm (2*b)];omega

variable [Fintype Ω] [DecidableEq Ω]

structure Fits (G : SimpleGraph V) (m b d : ℕ) (A : State Ω k) (B : V → State Ω k) : Prop where
  near : ∀ i, ((B i).val \ A.val).card ≤ m*d
  overlap : ∀ ⦃i j⦄, G.Adj i j → ((B i).val ∩ (B j).val).card ≤ b*d

def root (A : State Ω k) (B : V → State Ω k) : Option V → State Ω k
  | none => A
  | some v => B v

def state (F : Fold (graph G m b) Ω k) (v : Site G m b) : State Ω k := ⟨F.colors v,F.size v⟩

theorem row (hm : 0 < m) (hn : Fintype.card Ω = 2*k+d)
    (A : State Ω k) (B : V → State Ω k) (i : V) :
    Trip apart ((roads G m b).len (.inl i)) (B i) A ↔
      ((B i).val \ A.val).card ≤ m*d := by
  rw [criterion hn,spoke hm]
  simp [charge]

theorem path (hn : Fintype.card Ω = 2*k+d) (e : G.edgeSet) (X Y : State Ω k) :
    Trip apart ((roads G m b).len (.inr e)) X Y ↔
      (X.val ∩ Y.val).card ≤ b*d := by
  rw [criterion hn,rim,charge,ite_eq_right (by omega),show (2*b+1)/2 = b by omega]

omit [Fintype Ω] in
theorem on_edge {i j : V} {B : V → State Ω k} (e : G.edgeSet) (he : s(i,j) = e.val) :
    ((B (Stretch.left e)).val ∩ (B (Stretch.right e)).val).card =
      ((B i).val ∩ (B j).val).card := by
  rcases Sym2.eq_iff.mp ((Stretch.pair e).trans he.symm) with ⟨h,h'⟩|⟨h,h'⟩
  · rw [h,h']
  rw [h,h',Finset.inter_comm]

theorem read (hm : 0 < m) (hn : Fintype.card Ω = 2*k+d) (F : Fold (graph G m b) Ω k) :
    Fits G m b d (state F hub) (fun i => state F (old i)) := by
  have h := (roads G m b).read (f := state F) (B := apart) (fun _ _ e => F.separate e)
  constructor
  · intro i
    exact (row (G := G) (b := b) hm hn (state F hub) (fun j => state F (old j)) i).mp (h (.inl i))
  intro i j he
  let e : G.edgeSet := ⟨s(i,j),he⟩
  rw [← on_edge (B := fun v => state F (old v)) e (show s(i,j) = e.val from rfl)]
  exact (path (m := m) (b := b) hn e _ _).mp (h (.inr e))

variable {A : State Ω k} {B : V → State Ω k}

theorem Fits.fill (h : Fits G m b d A B) (hm : 0 < m) (hn : Fintype.card Ω = 2*k+d) :
    ∃ F : Fold (graph G m b) Ω k, F.colors hub = A.val ∧ ∀ i, F.colors (old i) = (B i).val := by
  have hh (e : Route G) : Trip apart ((roads G m b).len e)
      (root A B ((roads G m b).src e)) (root A B ((roads G m b).dst e)) := by
    cases e with
    | inl i => exact (row (G := G) (b := b) hm hn A B i).mpr (h.near i)
    | inr e => exact (path (m := m) (b := b) hn e _ _).mpr (h.overlap (Stretch.edge e))
  obtain ⟨f,hf,he⟩ := (roads G m b).extend sym _ hh
  exact ⟨⟨fun i => (f i).val,fun i => (f i).property,fun _ _ e => hf e⟩,
    congrArg Subtype.val (he none),fun i => congrArg Subtype.val (he (some i))⟩

end
end FracDenom.Spokes
