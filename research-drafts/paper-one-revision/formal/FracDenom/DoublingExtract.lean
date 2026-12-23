/-
The edges between mixed pairs read a coloring of the original graph on the common palette.
-/
import FracDenom.DoublingConnect

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}
variable {hc : 3 ≤ c} {B : Fold (graph hc G) Ω (2*k+1)} {z : Tri c}

theorem from_pool (U : Finset Ω) (L : V → Finset Ω) (w : ∀ x, L x ⊆ U) (r : ∀ x, (L x).card = k)
    (h : ∀ ⦃x y⦄, G.Adj x y → Disjoint (L x) (L y)) : HasFold G k U.card := by
  refine ⟨U,inferInstance,Fintype.card_coe _,⟨⟨fun x => (L x).subtype (· ∈ U),?_,?_⟩⟩⟩
  · intro x
    rw [card_subtype,filter_true_of_mem (fun i h => w x h),r]
  intro x y u
  exact disjoint_left.mpr fun _ i j =>
    disjoint_left.mp (h u) (mem_subtype.mp i) (mem_subtype.mp j)

theorem apart_mixed (B : Fold (graph hc G) Ω (2*k+1)) (z : Tri c) (u : G.Adj x y)
    (ha : a ∈ z.val) (hb : b ∈ z.val) (n : a ≠ b) :
    Disjoint (lists B x (some z) {a,extra hc z}) (lists B y (some z) {b,extra hc z}) := by
  have h := extra_out hc z
  rw [at_pair _ _ _ _ (card_pair (show a ≠ extra hc z from fun i => h (i ▸ ha))),
    at_pair _ _ _ _ (card_pair (show b ≠ extra hc z from fun i => h (i ▸ hb)))]
  exact B.separate (.inr ⟨u,.inr ⟨z,rfl,rfl,a,ha,b,hb,n,rfl,rfl⟩⟩)

theorem extract [Fintype Ω] (u : G.Connected) (B : Fold (graph hc G) Ω (2*k+1))
    (n : Fintype.card Ω + 2 = 2*c*(k+1)) : HasFold G (k+1) ((2*c-3)*(k+1)) := by
  obtain ⟨r⟩ := u.nonempty
  obtain ⟨Z,l,q,g⟩ := (coloring B r none).rule hc n
  let z : Tri c := ⟨Z,q.three⟩
  have h := q.all u g
  have ready (x) := q.read hc n (coloring B r none) g (coloring B x none) (h x)
    (coloring B x (some z)) (attached B x z)
  choose m p f e using ready
  let L (x : V) := tags (m x) (some (.inl (extra hc z)))
  rw [← q.pool_size (coloring B r none) g n]
  apply from_pool _ L
  · intro x
    rw [← e x]
    exact in_pool (f x) (extra_out hc z)
  · exact fun x => (p x).high _ (extra_out hc z)
  intro x y w
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < z.val.card by rw [z.property]; decide)
  obtain ⟨b,hb,d⟩ := exists_mem_ne (show 1 < z.val.card by rw [z.property]; decide) a
  apply Finset.disjoint_left.mpr
  intro o i j
  exact disjoint_left.mp (apart_mixed B z w ha hb d.symm)
    ((p x).mixed (coloring B x (some z)) (f x) ha (extra_out hc z) (mem_tags.mp i))
    ((p y).mixed (coloring B y (some z)) (f y) hb (extra_out hc z) (mem_tags.mp j))

end FracDenom.Doubling
