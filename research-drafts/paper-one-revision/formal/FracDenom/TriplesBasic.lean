/-
Intersecting families of triples on a finite alphabet.
-/
import FracDenom.EdgeGridThin

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


abbrev tri (W : Finset V) := W.powersetCard 3

theorem down {n : ℕ} (h : e ∈ W.powersetCard n) : e ⊆ W := (mem_powersetCard.mp h).1

theorem size {n : ℕ} (h : e ∈ W.powersetCard n) : e.card = n := (mem_powersetCard.mp h).2

theorem tri_add (h : e ∈ pairs W) (p : x ∈ W) (q : x ∉ e) : insert x e ∈ tri W :=
  mem_powersetCard.mpr ⟨insert_subset p (down h),by rw [card_insert_of_notMem q,size h]⟩

theorem tri_del (h : e ∈ tri W) (n : x ∈ e) : e.erase x ∈ pairs W :=
  mem_powersetCard.mpr ⟨(erase_subset ..).trans (down h),by rw [card_erase_of_mem n,size h]⟩

theorem pair_third (h : e.card = 3) (p : f.card = 2) (u : f ⊆ e) :
    ∃ x ∈ e, x ∉ f ∧ e = insert x f := by
  obtain ⟨x,hx,n⟩ := not_subset.mp (show ¬e ⊆ f from
    fun w => by have := card_le_card w; omega)
  exact ⟨x,hx,n,(eq_of_subset_of_card_le (insert_subset hx u)
    (by rw [card_insert_of_notMem n]; omega)).symm⟩

theorem three (ha : a ∈ W) (hb : b ∈ W) (hx : x ∈ W)
    (n : a ≠ b) (p : a ≠ x) (q : b ≠ x) : {a,b,x} ∈ tri W :=
  tri_add (in_pair hb hx q) ha (by simp [n,p])

theorem one_of_three (h : e.card = 3) (p : a ∈ e) (q : b ∈ e) (r : x ∈ e)
    (n : a ≠ b) (s : a ≠ x) (t : b ≠ x) : e = {a,b,x} :=
  (eq_of_subset_of_card_le (insert_subset p (insert_subset q (singleton_subset_iff.mpr r)))
    (by rw [h,size (three p q r n s t)])).symm

def Hits (A : Finset (Finset V)) (e : Finset V) : Prop := ∀ ⦃f⦄, f ∈ A → Meet f e

structure Family (W : Finset V) (A : Finset (Finset V)) : Prop where
  sub : A ⊆ tri W
  meet : Cluster A

structure Free (W : Finset V) (A : Finset (Finset V))  : Prop extends Family W A where
  off : ∀ x, ∃ e ∈ A, x ∉ e

structure Full (W : Finset V) (A : Finset (Finset V))  : Prop extends Free W A where
  add : ∀ ⦃e⦄, e ∈ tri W → Hits A e → e ∈ A

theorem Family.grow (p : Family W A) (h : e ∈ tri W) (k : Hits A e) :
    Family W (insert e A) := by
  refine ⟨insert_subset h p.sub,?_⟩
  intro f hf g hg
  rcases mem_insert.mp hf with rfl|u <;> rcases mem_insert.mp hg with rfl|v
  · obtain ⟨a,z⟩ := card_pos.mp (show 0 < g.card by rw [size h]; decide)
    exact ⟨a,z,z⟩
  · exact (k v).symm
  · exact k u
  exact p.meet u v

theorem Family.complete (p : Family W A) :
    ∃ B, A ⊆ B ∧ Family W B ∧ (∀ ⦃e⦄, e ∈ tri W → Hits B e → e ∈ B) := by
  let L := (tri W).powerset.filter (fun B => A ⊆ B ∧ Family W B)
  have h : A ∈ L := mem_filter.mpr ⟨mem_powerset.mpr p.sub,Subset.rfl,p⟩
  obtain ⟨B,b,u⟩ := exists_max_image L Finset.card ⟨A,h⟩
  obtain ⟨l,q⟩ : A ⊆ B ∧ Family W B := (mem_filter.mp b).2
  refine ⟨B,l,q,?_⟩
  intro e v t
  by_contra n
  have i := q.grow v t
  have k := u (insert e B) (mem_filter.mpr
    ⟨mem_powerset.mpr i.sub,l.trans (subset_insert ..),i⟩)
  rw [card_insert_of_notMem n] at k
  omega

theorem Free.complete (p : Free W A) : ∃ B, A ⊆ B ∧ Full W B := by
  obtain ⟨B,l,q,b⟩ := p.toFamily.complete
  refine ⟨B,l,⟨⟨q,?_⟩,b⟩⟩
  intro x
  obtain ⟨e,h,n⟩ := p.off x
  exact ⟨e,l h,n⟩

theorem Hits.mono (h : Hits A e) (k : e ⊆ f) : Hits A f := by
  intro g hg
  obtain ⟨v,p,q⟩ := h hg
  exact ⟨v,p,k q⟩

theorem Full.include_pair (p : Full W A) (h : Hits A e) (n : f ∈ tri W)
    (u : e ⊆ f) : f ∈ A := p.add n (h.mono u)

end FracDenom.Triples
