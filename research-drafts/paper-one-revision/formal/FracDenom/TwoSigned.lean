/-
Simultaneous signed tests on a graph of treewidth at most two.
-/
import FracDenom.TwoTree
import FracDenom.TwoRoute

open Finset SimpleGraph
namespace FracDenom.Two

variable {V Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Fintype ι]
    {n : ℕ} {a : V → ℕ} {T : Tests V} {L : Lengths V} {G : SimpleGraph V}
    {S : Finset V} {X : V → Finset Ω} {i j : V}

def Supported (T : Tests V) (G : SimpleGraph V) :=
  ∀ ⦃i j b w⦄, T i j b w → G.Adj i j ∨ i = j

theorem Closed.solve (h : Closed n a L) (hn : Fintype.card Ω = n)
    (D : TreeDecomp G ι) (hD : ∀ i, (D.bag i).card ≤ 3)
    (ht : Supported T G) (hb : ∀ ⦃i j b w⦄, T i j b w → L i j b ≤ w)
    (r : ι) (hs : S ⊆ D.bag r) (ha : On n a L S X) :
    ∃ Y, Solves n a T Y ∧ ∀ i ∈ S, Y i = X i := by
  obtain ⟨Y,hy,he⟩ := h.propagate hn D hD r hs ha
  refine ⟨Y,⟨?_,?_⟩,he⟩
  · intro i
    obtain ⟨t,ht⟩ := D.vertex i
    exact (hy t).size i ht
  · intro i j b w hw
    have hbag : ∃ t, i ∈ D.bag t ∧ j ∈ D.bag t := by
      rcases ht hw with hj|rfl
      · exact D.edge i j hj
      · obtain ⟨t,hi⟩ := D.vertex i
        exact ⟨t,hi,hi⟩
    obtain ⟨t,hi,hj⟩ := hbag
    obtain ⟨hp,hq⟩ := (hy t).compare i hi j hj
    apply le_trans _ (hb hw)
    cases b <;> simp [cost] <;> omega

theorem Solves.on (h : Solves n a T X) (hn : Fintype.card Ω = n) (S : Finset V) :
    On n a (shortest n a T) S X := by
  refine ⟨fun i _ => h.size i, fun i _ j _ => ⟨h.route hn (shortest_route n a T i j false),?_⟩⟩
  have hh := h.route hn (shortest_route n a T i j true)
  simp [cost] at hh
  omega

theorem extension (hn : Fintype.card Ω = n) (hr : ∀ i, a i ≤ n) (hp : Parity n a T)
    (D : TreeDecomp G ι) (hD : ∀ i, (D.bag i).card ≤ 3)
    (ht : Supported T G) (r : ι) (hs : S ⊆ D.bag r) :
    (∃ Y, Solves n a T Y ∧ ∀ i ∈ S, Y i = X i) ↔
    Consistent n a T ∧ On n a (shortest n a T) S X := by
  constructor
  · rintro ⟨Y,hy,he⟩
    exact ⟨hy.consistent hn,(hy.on hn S).congr (fun i hi => (he i hi).symm)⟩
  · rintro ⟨hc,ha⟩
    exact (closed hr hp hc).solve hn D hD ht (fun _ _ _ _ t => (Route.test t).bound) r hs ha

theorem feasible (hn : Fintype.card Ω = n) (hr : ∀ i, a i ≤ n) (hp : Parity n a T)
    (hG : TreewidthLE G 2) (ht : Supported T G) :
    (∃ X : V → Finset Ω, Solves n a T X) ↔ Consistent n a T := by
  obtain ⟨ι,f,D,hD⟩ := hG
  obtain ⟨r⟩ := D.isTree.1.nonempty
  simpa [show On n a (shortest n a T) ∅ (fun _ => (∅ : Finset Ω)) from
    ⟨by simp,by simp⟩] using
    (extension (X := fun _ => ∅) hn hr hp D hD ht r (empty_subset _))

section Pair
variable [DecidableEq V]

omit [Fintype ι] in
theorem together (D : TreeDecomp (G ⊔ edge i j) ι) :
    ∃ r, {i,j} ⊆ D.bag r := by
  by_cases he : i = j
  · subst j
    simpa using D.vertex i
  · obtain ⟨r,hi,hj⟩ := D.edge i j (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,he⟩))
    exact ⟨r,Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)⟩

omit [DecidableEq V] in
theorem Supported.enlarge (ht : Supported T G) (i j : V) :
    Supported T (G ⊔ edge i j) :=
  fun _ _ _ _ t => (ht t).imp_left Or.inl

omit [Fintype Ω] in
theorem Closed.on_pair (h : Closed n a L)
    (hi : (X i).card = a i) (hj : (X j).card = a j)
    (hd : Allows n L i j (dist (X i) (X j))) : On n a L {i,j} X := by
  constructor
  · simp [hi,hj]
  · intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rw [self]; exact h.same _
    · exact hd
    · rw [comm]; exact h.flip hd
    · rw [self]; exact h.same _

theorem Closed.prescribe (h : Closed n a L) (hn : Fintype.card Ω = n)
    (hG : TreewidthLE (G ⊔ edge i j) 2)
    (ht : Supported T G) (hb : ∀ ⦃i j b w⦄, T i j b w → L i j b ≤ w)
    {A B : Finset Ω} (ha : A.card = a i) (hb' : B.card = a j)
    (hd : Allows n L i j (dist A B)) (he : i = j → A = B) :
    ∃ Y, Solves n a T Y ∧ Y i = A ∧ Y j = B := by
  obtain ⟨ι,f,D,hD⟩ := hG
  obtain ⟨r,hr⟩ := together D
  let Z := Function.update (fun _ => B) i A
  have hi : Z i = A := Function.update_self ..
  have hj : Z j = B := by
    by_cases e : i = j
    · rw [← e,hi,he e]
    · exact Function.update_of_ne (Ne.symm e) _ _
  have hz : On n a L {i,j} Z := by
    apply h.on_pair
    · rw [hi,ha]
    · rw [hj,hb']
    · rw [hi,hj]; exact hd
  obtain ⟨Y,hy,hY⟩ := h.solve hn D hD (ht.enlarge i j) hb r hr hz
  exact ⟨Y,hy,(hY i (by simp)).trans hi,(hY j (by simp)).trans hj⟩

end Pair

end FracDenom.Two
