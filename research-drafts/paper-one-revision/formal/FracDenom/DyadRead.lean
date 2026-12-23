/-
A boundary condition on a named alphabet. Restriction supplies a
lower bound. The converse fills the graph at equality and leaves
every old list unchanged.
-/
import FracDenom.DyadTiles

open SimpleGraph
namespace FracDenom.Dyad
open Seam Halves Excess

variable {V W U Ω : Type} [DecidableEq Ω] {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {f : V ↪ W} {g : W ↪ U}
    {u v : V} {k x y z a b n : ℕ} {T : SimpleGraph (Face n)}

structure Reads (Ω : Type) [DecidableEq Ω] (k x : ℕ) (G : SimpleGraph V)
    (u v : V) (H : SimpleGraph W) (f : V ↪ W) : Prop where
  lower : ∀ F : W → State Ω k, Valid H apart F →
    Valid G apart (F ∘ f) ∧ x ≤ meet (F (f u)) (F (f v))
  fill : ∀ F : V → State Ω k, Valid G apart F → meet (F u) (F v) = x →
    ∃ L : W → State Ω k, Valid H apart L ∧ ∀ i, L (f i) = F i

theorem Reads.prepend (e : u ≠ v) {i j : Face n} {p : Plus V n ↪ W}
    (h : Reads Ω k x (graph G e T) (link e n i) (link e n j) H p)
    (lower : ∀ F : Face n → State Ω k, Valid T apart F →
      x ≤ meet (F i) (F j) → y ≤ meet (F 0) (F 1))
    (fill : ∀ P Q : State Ω k, meet P Q = y →
      ∃ F : Face n → State Ω k, Valid T apart F ∧ F 0 = P ∧ F 1 = Q ∧ meet (F i) (F j) = x) :
    Reads Ω k y G u v H ((old V n).trans p) := by
  constructor
  · intro F hF
    obtain ⟨ht,hl⟩ := h.lower F hF
    exact ⟨Seam.left ht,lower _ (Seam.right ht) hl⟩
  intro F hF hf
  obtain ⟨R,hR,ha,hb,hx⟩ := fill _ _ hf
  have hh := paste_right (n := n) e ha.symm hb.symm
  have hr : Valid (graph G e T) apart (paste F R) := Seam.join e ha.symm hb.symm hF hR
  obtain ⟨L,hL,hl⟩ := h.fill (paste F R) hr (by rw [hh,hh,hx])
  exact ⟨L,hL,fun j => hl (.inl j)⟩

theorem Reads.series (e : u ≠ v) {p : Plus V 1 ↪ W}
    (h : Reads Ω k x (graph G e (⊥ : SimpleGraph (Face 1))) (.inl u) (.inr 0) H p)
    (q : Reads Ω k y H (p (.inr 0)) (p (.inl v)) K g)
    (hx : x ≤ k) (hy : y ≤ k) (he : x+y = z+k) :
    Reads Ω k z G u v K (((old V 1).trans p).trans g) := by
  constructor
  · intro F hF
    obtain ⟨hb,h₂⟩ := q.lower F hF
    obtain ⟨ha,h₁⟩ := h.lower _ hb
    let R := (F ∘ g) ∘ p
    have h₃ := triangle (R (.inl u)) (R (.inr 0)) (R (.inl v))
    change x ≤ meet (R _) (R _) at h₁
    change y ≤ meet (R _) (R _) at h₂
    refine ⟨Seam.left ha,?_⟩
    change z ≤ meet (R (.inl u)) (R (.inl v))
    omega
  intro F hF hf
  obtain ⟨Y,hx',hy'⟩ := middle hx hy he _ _ hf
  let R : Plus V 1 → State Ω k := Sum.elim F (fun _ => Y)
  have hv : Valid (graph G e (⊥ : SimpleGraph (Face 1))) apart R := by
    intro i j a
    rcases choices a with ⟨_,_,t,rfl,rfl⟩|⟨_,_,t,_,_⟩
    · exact hF t
    exact t.elim
  obtain ⟨L,hL,hl⟩ := h.fill R hv hx'
  obtain ⟨M,hM,hm⟩ := q.fill L hL (by rw [hl,hl]; exact hy')
  exact ⟨M,hM,fun j => (hm _).trans (hl (.inl j))⟩

variable [Fintype Ω]

theorem reads_base (e : u ≠ v) (hn : Fintype.card Ω = 8*a+3*b) (hk : k = 3*a+b) :
    Reads Ω k (2*a) G u v (graph G e (n := 4) opener) (old V 4) := by
  have h : Fintype.card Ω = 2*k+(2*a+b) := by omega
  constructor
  · intro F hF
    have ht := (opener_iff h _ _).mpr ⟨_,Seam.right hF,rfl,rfl⟩
    unfold strong at ht
    exact ⟨Seam.left hF,by change 2*a ≤ meet (F (link e 4 0)) (F (link e 4 1)); omega⟩
  intro F hF hf
  obtain ⟨L,hL,hl,hr⟩ := (opener_iff h (F u) (F v)).mp (by unfold strong; omega)
  exact ⟨paste F L,Seam.join e hl.symm hr.symm hF hL,fun _ => rfl⟩

theorem Reads.shift (e : u ≠ v) {p : Plus V 3 ↪ W}
    (h : Reads Ω k x (graph G e (n := 3) liftGraph) (link e 3 2) (link e 3 3) H p)
    (hn : Fintype.card Ω = 8*a+3*b) (hk : k = 3*a+b) :
    Reads Ω k (x+a) G u v H ((old V 3).trans p) := by
  apply h.prepend e
  · intro F hF hx
    have ht := (lift_iff (F 0) (F 1) (F 2) (F 3) (F 4)).mpr ⟨F,hF,rfl,rfl,rfl,rfl,rfl⟩
    exact (Nat.add_le_add_right hx _).trans (ht.bound hn hk)
  intro P Q hp
  obtain ⟨A,B,C,hx,hs⟩ := expand hn hk P Q hp.ge
  obtain ⟨F,hF,ha,hb,rfl,rfl,_⟩ := (lift_iff ..).mp hs
  exact ⟨F,hF,ha,hb,hx⟩

theorem Reads.half (e : u ≠ v) {p : Plus V 20 ↪ W}
    (h : Reads Ω k x (graph G e (n := 20) turned) (link e 20 2) (link e 20 3) H p)
    (hn : Fintype.card Ω = 8*a+3*b) (hk : k = 3*a+b)
    (hx : a ≤ x) (hy : a ≤ y) (hh : y+2*b ≤ 2*a) (he : x+a = 2*y+5*b) :
    Reads Ω k y G u v H ((old V 20).trans p) := by
  have hd : Fintype.card Ω = 2*k+(2*a+b) := by omega
  apply h.prepend e
  · intro F hF hl
    obtain ⟨E,R,ht⟩ := (turn_iff hd (F 0) (F 1) (F 2) (F 3)).mpr ⟨F,hF,rfl,rfl,rfl,rfl⟩
    have := ht.bound
    omega
  intro P Q hp
  obtain ⟨A,B,hx',hs⟩ := halve hn hk hx hy hh he P Q hp
  obtain ⟨F,hF,ha,hb,rfl,rfl⟩ := (turn_iff hd ..).mp hs
  exact ⟨F,hF,ha,hb,hx'⟩

end FracDenom.Dyad
