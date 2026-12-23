/-
A triangle of one color in each four. Mixed triples are forced at its three edges.
-/
import FracDenom.OpenPathsFour

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


theorem Allocation.owner (p : Allocation W M F E B' G) (k : e ∈ G) :
    ∃ i ∈ M, e ∈ B' i := by rw [← p.all] at k; exact mem_biUnion.mp k

theorem Four.center (q : Four W G S) (p : rays x T ⊆ G) (t : Root W A x T)
    (k : e ∈ pairs S) (l : e ∈ rays x T) :
    x ∈ S ∧ S = insert x T := by
  obtain ⟨z,j,rfl⟩ := mem_image.mp l
  obtain ⟨b,a⟩ := q.from_center p j (down k (by simp))
  exact ⟨b,(eq_of_subset_of_card_le (insert_subset b a) (by
    rw [q.order,card_insert_of_notMem t.off,size t.base])).symm⟩

theorem Allocation.star_part (p : Allocation W M F E B' G) (q : Four W G S)
    (k : e ∈ pairs S) (h : i ∈ M) (l : e ∈ B' i)
    (t : Root W (F i) x T) (b : B' i = rays x T) :
    x ∈ S ∧ S = insert x T ∧ ∀ z ∈ S, z ≠ x → {x,z} ∈ B' i := by
  have d := p.edge h
  rw [b] at d l ⊢
  obtain ⟨v,m⟩ := q.center d t k l
  exact ⟨v,m,fun z a n => ray ((mem_insert.mp (show z ∈ insert x T by rwa [← m])).resolve_left n) _⟩

theorem Allocation.majority (p : Allocation W M F E B' G) (q : Four W G S)
    (m : G.card = M.card*3) :
    ∃ i ∈ M, ∃ T ∈ tri S, B' i = pairs T := by
  have branch (e) (k : e ∈ pairs S) :
      (∃ i ∈ M, ∃ T ∈ tri S, B' i = pairs T) ∨
        (∃ i ∈ M, ∃ x ∈ S, x ∈ e ∧ (∀ z ∈ S, z ≠ x → {x,z} ∈ B' i) ∧ ∀ f ∈ B' i, x ∈ f) := by
    obtain ⟨i,h,l⟩ := p.owner (q.inside k)
    rcases p.top m h with ⟨T,t,b⟩|⟨x,T,t,b⟩
    · have a := p.edge h
      rw [b] at l a
      obtain ⟨z,g⟩ := card_pos.mp (by rw [size k]; decide : 0 < e.card)
      exact .inl ⟨_,h,T,mem_powersetCard.mpr
        ⟨q.from_all a (down l g) (down k g),size t.base⟩,b⟩
    obtain ⟨a,_,v⟩ := p.star_part q k h l t b
    have g := ray_center (show e ∈ rays x T by rwa [← b])
    exact .inr ⟨i,h,x,a,g,v,fun _ o => ray_center (b ▸ o : _ ∈ rays x T)⟩
  obtain ⟨e,k⟩ := card_pos.mp (by rw [q.six]; decide : 0 < (pairs S).card)
  rcases branch _ k with l|⟨i,h,x,u,_,d,through⟩
  · exact l
  obtain ⟨f,s,a⟩ := exists_subset_card_eq
    (show 2 ≤ (S.erase x).card by rw [card_erase_of_mem u,q.order]; decide)
  have r : f ∈ pairs S := mem_powersetCard.mpr ⟨s.trans (erase_subset ..),a⟩
  rcases branch _ r with l|⟨j,t,y,v,g,b,_⟩
  · exact l
  have n := (mem_erase.mp (s g)).1
  have l : i = j := p.only h t (d y v n) (by rw [pair_comm]; exact b x u n.symm)
  subst j
  obtain ⟨z,w,n'⟩ := exists_mem_ne (by omega : 1 < f.card) y
  obtain ⟨z',j⟩ := mem_erase.mp (s w)
  have c := through _ (b z j n')
  exact ((show x ∉ ({y,z} : Finset V) by simp [n.symm,z'.symm]) c).elim

end FracDenom.OpenPaths
