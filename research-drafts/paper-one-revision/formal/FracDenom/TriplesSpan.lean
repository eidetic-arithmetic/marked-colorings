/-
Four letters suffice for the two sides without a common point.
-/
import FracDenom.TriplesCross

open Finset
namespace FracDenom.Triples

open EdgeGrid
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}


theorem NoPoint.inside (p : NoPoint P) (c : Cross P Q) (j : Q ⊆ pairs U)
    (d : ∀ e ∈ P, e ⊆ S) : ∀ e ∈ Q, e ⊆ S := by
  intro e he x hx
  obtain ⟨y,_,rfl⟩ := second (size (j he)) hx
  by_contra z
  apply p y
  intro f hf
  exact (meet_pair.mp (c hf he)).resolve_left fun k => z (d _ hf k)

theorem NoPoint.span (p : NoPoint P) (q : NoPoint Q) (c : Cross P Q)
    (h : P ⊆ pairs U) (j : Q ⊆ pairs U) (d : 5 ≤ U.card) :
    ∃ S : Finset V, S.card ≤ 4 ∧ (∀ e ∈ P, e ⊆ S) ∧ ∀ e ∈ Q, e ⊆ S := by
  rcases cluster_or_split P with t|⟨e,r,f,s,k⟩
  · obtain ⟨x,w⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨a,b,u,n₁,n₂,m,k,l⟩ :=
      adjacent (fun _ g => size (h g)) t (p.two w h)
    have r : {b,u} ∈ P := by
      by_contra z
      exact p a fun e he =>
        (two_meet (size (h he)) m (t he k) (t he l)).resolve_right fun v => z (v ▸ he)
    have s : P ⊆ {{a,b},{a,u},{b,u}} := by
      intro e he
      rcases two_meet (size (h he)) m (t he k) (t he l) with g|g
      · rcases meet_pair.mp (t he r) with v|v
        · simp [eq_edge (size (h he)) g v n₁]
        simp [eq_edge (size (h he)) g v n₂]
      simp [g]
    have a' : ∀ e ∈ P, e ⊆ ({a,b,u} : Finset V) := by
      intro e he
      have l' := s he
      simp only [mem_insert,mem_singleton] at l'
      rcases l' with rfl|rfl|rfl <;> simp [insert_subset_iff]
    exact ⟨{a,b,u},by rw [size (three (down (h k) (by simp)) (down (h k) (by simp))
      (down (h l) (by simp)) n₁ n₂ m)]; decide,a',p.inside c j a'⟩
  have t : ∀ g ∈ Q, g ⊆ e ∪ f := by
    intro g hg
    obtain ⟨x,i,b⟩ := c.symm hg r
    obtain ⟨y,l,a⟩ := c.symm hg s
    have n : x ≠ y := by rintro rfl; exact disjoint_left.mp k b a
    rw [eq_edge (size (j hg)) i l n]
    simp [insert_subset_iff,b,a]
  exact ⟨e ∪ f,by rw [card_union_of_disjoint k,size (h r),size (h s)],q.inside c.symm h t,t⟩

theorem NoPoint.unused (p : NoPoint P) (q : NoPoint Q) (c : Cross P Q)
    (h : P ⊆ pairs U) (j : Q ⊆ pairs U) (d : 5 ≤ U.card) :
    ∃ x ∈ U, freq P x = 0 ∧ freq Q x = 0 := by
  obtain ⟨S,l,a,b⟩ := p.span q c h j d
  obtain ⟨x,hx,n⟩ := not_subset.mp (show ¬U ⊆ S from
    fun t => by have := card_le_card t; omega)
  have w (R : Finset (Finset V)) (u : ∀ e ∈ R, e ⊆ S) : freq R x = 0 :=
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun e he =>
      n (u e (at_iff.mp he).1 (at_iff.mp he).2))
  exact ⟨x,hx,w _ a,w _ b⟩

end FracDenom.Triples
