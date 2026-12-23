/-
A selection of at most three pairs for each maximal family.
-/
import FracDenom.OpenPathsDensity

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}


noncomputable def rays (x : V) (S : Finset V) := S.image (fun y => ({x,y} : Finset V))

theorem ray (h : y ∈ S) (x : V) : {x,y} ∈ rays x S := mem_image.mpr ⟨y,h,rfl⟩
theorem rays_card (x : V) (S : Finset V) : (rays x S).card = S.card :=
  card_image_of_injective _ (fun _ _ => same_end.mp)
theorem rays_in (m : x ∈ W) (s : S ⊆ W) (n : x ∉ S) : rays x S ⊆ pairs W := by
  intro e h
  obtain ⟨y,k,rfl⟩ := mem_image.mp h
  exact in_pair m (s k) (by grind)

def Choice (W : Finset V) (A K : Finset (Finset V)) : Prop :=
  (K.card ≤ 2 ∧ K ⊆ pairs W ∧ 3*(leftOver K A).card + 10*K.card ≤ 30) ∨
  (∃ T, Majority W A T ∧ K = pairs T) ∨
    (∃ x T, Root W A x T ∧ K = rays x T)

theorem Choice.sub (c : Choice W A K) : K ⊆ pairs W := by
  rcases c with h|⟨T,t,rfl⟩|⟨x,T,t,rfl⟩
  · exact h.2.1
  · intro e g
    exact mem_powersetCard.mpr ⟨(down g).trans (down t.base),size g⟩
  exact rays_in t.center (down t.base) t.off

theorem Choice.cap (c : Choice W A K) : K.card ≤ 3 := by
  rcases c with h|⟨T,t,rfl⟩|⟨x,T,t,rfl⟩
  · exact h.1.trans (by decide)
  · exact (card_three (size t.base)).le
  rw [rays_card,size t.base]

theorem choose_pairs (p : Full W A) (m : 7 ≤ W.card) : ∃ K, Choice W A K := by
  rcases p.classify m with t|t|t|t
  · rcases t.form with ⟨x,T,a⟩|⟨T,a⟩
    · exact ⟨_,.inr (.inr ⟨x,T,a,rfl⟩)⟩
    exact ⟨_,.inr (.inl ⟨T,a,rfl⟩)⟩
  · obtain ⟨K,l,d,a⟩ := t.cover.use
    exact ⟨K,.inl ⟨d.le,l,by omega⟩⟩
  · obtain ⟨K,l,d,a⟩ := t.cover.use
    exact ⟨K,.inl ⟨by omega,l,by omega⟩⟩
  have k : (leftOver ∅ A).card ≤ 10 := (card_filter_le ..).trans t
  exact ⟨∅,.inl ⟨by simp,empty_subset _,by rw [card_empty]; omega⟩⟩

theorem leftOver_anti (h : K ⊆ G) (A : Finset (Finset V)) :
    leftOver G A ⊆ leftOver K A := by
  intro e k
  obtain ⟨i,j⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨i,fun _ g => j (h g)⟩

theorem unused_majority (t : Majority W A T) (s : pairs T ⊆ G) :
    leftOver G A = ∅ := by
  refine eq_empty_of_forall_notMem fun e i => ?_
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨f,g,u⟩ := t.rule a
  exact b (s g) u

theorem unused_root (t : Root W A x T) (s : rays x T ⊆ G) :
    leftOver G A ⊆ {T} := by
  intro e i
  obtain ⟨a,b⟩ := mem_filter.mp i
  apply mem_singleton.mpr
  rcases t.rule a with n|⟨l,y,u,v⟩
  · exact n
  exact (b (s (ray v _)) (by simp [insert_subset_iff,l,u])).elim

theorem even_inside (h : G ⊆ pairs W) (d : Avoid G T) (p : f ∈ pairs T)
    (l : rays x T ⊆ G) : inside G (insert x f) = rays x f := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨k,b⟩ := inside_iff.mp he
    by_cases r : x ∈ e
    · obtain ⟨z,n,rfl⟩ := second (size (h k)) r
      exact ray ((mem_insert.mp (b (mem_insert_of_mem (mem_singleton_self _)))).resolve_left
        n.symm) x
    have q : e ⊆ f := fun _ i => (mem_insert.mp (b i)).resolve_left (by grind)
    exact (d k (q.trans (down p))).elim
  intro e he
  obtain ⟨y,a,rfl⟩ := mem_image.mp he
  exact inside_iff.mpr ⟨l (ray (down p a) _),by simp [insert_subset_iff,a]⟩

end FracDenom.OpenPaths
