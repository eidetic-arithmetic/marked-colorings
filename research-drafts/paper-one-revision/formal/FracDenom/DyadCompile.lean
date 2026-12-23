/-
Turn any derivation into a graph in an arbitrary finite host.
The graph is independent of the alphabet and of the dilation.
-/
import FracDenom.DyadAll
import FracDenom.DyadRead

open SimpleGraph
namespace FracDenom.Dyad
open Seam Excess

structure Insert {V W : Type} [Fintype V] [Fintype W] (a b x n : ℕ)
    (G : SimpleGraph V) (u v : V) (H : SimpleGraph W) (f : V ↪ W) : Prop where
  order : 3 ≤ Fintype.card W
  cost : Fintype.card W ≤ Fintype.card V + n
  layout : Preserve G u v H f
  degree : Budget G u v H f
  reads : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k m : ℕ),
    Fintype.card Ω = 8*(m*a)+3*(m*b) → k = 3*(m*a)+m*b → Reads Ω k (m*x) G u v H f

def Makes (a b x n : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) {u v : V}, 3 ≤ Fintype.card V → u ≠ v →
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (f : V ↪ W), Insert a b x n G u v H f

variable {a b n x y z l : ℕ}

theorem makes_base : Makes a b (2*a) 4 := by
  intro V _ G u v ho e
  refine ⟨Plus V 4,inferInstance,graph G e Halves.opener,old V 4,?_,?_,
    join_tile.base ho e,join_thin.budget e,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rw [Fintype.card_sum,Fintype.card_fin]
  intro Ω _ _ k m hn hk
  rw [show m*(2*a) = 2*(m*a) by ring]
  exact reads_base e hn hk

theorem Makes.shift (h : Makes a b x n) : Makes a b (x+a) (n+3) := by
  intro V _ G u v ho e
  have hp : 3 ≤ Fintype.card (Plus V 3) := by rw [Fintype.card_sum,Fintype.card_fin]; omega
  obtain ⟨W,i,H,f,t⟩ := h (graph G e (n := 3) liftGraph) hp
    ((link e 3).injective.ne (by decide : (2 : Face 3) ≠ 3))
  refine ⟨W,i,H,(old V 3).trans f,t.order,?_,
    lift_tile.one (by decide) ho e t.layout,
    lift_thin.next e (by decide) (by decide) t.degree,?_⟩
  · have c := t.cost
    rw [Fintype.card_sum,Fintype.card_fin] at c
    omega
  intro Ω _ _ k m hn hk
  rw [mul_add]
  exact (t.reads Ω k m hn hk).shift e hn hk

theorem Makes.half (h : Makes a b x n) (hx : a ≤ x) (hy : a ≤ y)
    (hh : y+2*b ≤ 2*a) (he : x+a = 2*y+5*b) : Makes a b y (n+20) := by
  intro V _ G u v ho e
  have hp : 3 ≤ Fintype.card (Plus V 20) := by rw [Fintype.card_sum,Fintype.card_fin]; omega
  obtain ⟨W,i,H,f,t⟩ := h (graph G e (n := 20) turned) hp
    ((link e 20).injective.ne (by decide : (2 : Face 20) ≠ 3))
  refine ⟨W,i,H,(old V 20).trans f,t.order,?_,
    turn_tile.one (by decide) ho e t.layout,
    turn_thin.next e (by decide) (by decide) t.degree,?_⟩
  · have c := t.cost
    rw [Fintype.card_sum,Fintype.card_fin] at c
    omega
  intro Ω _ _ k m hn hk
  apply (t.reads Ω k m hn hk).half e hn hk (Nat.mul_le_mul_left m hx) (Nat.mul_le_mul_left m hy)
  · linarith only [Nat.mul_le_mul_left m hh]
  · linarith only [congrArg (fun z => m*z) he]

theorem Makes.series (h : Makes a b x n) (h' : Makes a b y l)
    (hx : x ≤ 3*a+b) (hy : y ≤ 3*a+b) (he : x+y = z+(3*a+b)) :
    Makes a b z (n+l+1) := by
  intro V _ G u v ho e
  have hp : 3 ≤ Fintype.card (Plus V 1) := by rw [Fintype.card_sum,Fintype.card_fin]; omega
  let L := graph G e (⊥ : SimpleGraph (Face 1))
  obtain ⟨W,i,H,f,t⟩ := h L hp (by simp : (Sum.inl u : Plus V 1) ≠ .inr 0)
  obtain ⟨U,j,K,g,s⟩ := h' H t.order
    (f.injective.ne (by simp : (Sum.inr 0 : Plus V 1) ≠ .inl v))
  refine ⟨U,j,K,((old V 1).trans f).trans g,s.order,?_,
    series_tile.two (by decide) (by decide) ho e t.layout s.layout,split_budget e t.degree s.degree,?_⟩
  · have c := t.cost
    have d := s.cost
    rw [Fintype.card_sum,Fintype.card_fin] at c
    omega
  intro Ω _ _ k m hn hk
  apply (t.reads Ω k m hn hk).series e (s.reads Ω k m hn hk)
  · linarith only [hk,Nat.mul_le_mul_left m hx]
  · linarith only [hk,Nat.mul_le_mul_left m hy]
  · linarith only [hk,congrArg (fun z => m*z) he]

theorem Code.compile (h : Code a b x n) : Makes a b x n := by
  induction h with
  | base => exact makes_base
  | shift _ e _ ih => rw [e]; exact ih.shift
  | series h h' he ih ih' => exact ih.series ih' h.range h'.range he
  | half _ hx hy hh he ih => exact ih.half hx hy hh he
  | grow _ le ih =>
    intro V _ G u v ho e
    obtain ⟨W,i,H,f,t⟩ := ih G ho e
    exact ⟨W,i,H,f,{ t with cost := t.cost.trans (Nat.add_le_add_left le _) }⟩

end FracDenom.Dyad
