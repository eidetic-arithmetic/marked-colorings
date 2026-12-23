/-
Bounds for one edge, two incident edges, and intersecting families.
-/
import FracDenom.EdgeGridLetters

open Finset
namespace FracDenom.EdgeGrid

open scoped Classical
variable {V : Type} {S Z e f g : Finset V} {A B : Finset (Finset V)}
variable {a b x y u v : V}

def Cluster (A : Finset (Finset V)) := ∀ ⦃e⦄, e ∈ A → ∀ ⦃f⦄, f ∈ A → Meet e f

def Cross (A B : Finset (Finset V)) := ∀ ⦃e⦄, e ∈ A → ∀ ⦃f⦄, f ∈ B → Meet e f

def Through (A : Finset (Finset V)) (x : V) := ∀ ⦃e⦄, e ∈ A → x ∈ e

def Split (A : Finset (Finset V)) := ∃ e ∈ A, ∃ f ∈ A, Disjoint e f

theorem cluster_or_split (A : Finset (Finset V)) : Cluster A ∨ Split A := by
  simp only [Cluster,Split,meet_iff]
  by_cases h : ∃ e ∈ A, ∃ f ∈ A, Disjoint e f
  · exact .inr h
  exact .inl fun e p f q r => h ⟨e,p,f,q,r⟩

theorem Cross.symm (h : Cross A B) : Cross B A :=
  fun _ p _ q => (h q p).symm

theorem through_le (h : A ⊆ pairs S) (k : Through A a) : A.card ≤ S.card-1 :=
  (card_le_card (show A ⊆ star S a from fun _ he => mem_filter.mpr ⟨h he,k he⟩)).trans
    (star_le _ _)

theorem meet_le (h : A ⊆ pairs S) (d : 2 ≤ S.card) (k : f.card = 2)
    (m : ∀ ⦃e⦄, e ∈ A → Meet e f) : A.card ≤ 2*S.card-3 := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp k
  have hs : A ⊆ star S a ∪ star S b := by
    intro e he
    rcases meet_pair.mp (m he) with g|g
    · exact mem_union_left _ (mem_filter.mpr ⟨h he,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h he,g⟩)
  have ht := card_le_card hs
  have := star_le S a
  have := star_le S b
  have := card_union_add_card_inter (star S a) (star S b)
  by_cases p : a ∈ S
  · by_cases q : b ∈ S
    · have hi : 0 < (star S a ∩ star S b).card :=
        card_pos.mpr ⟨{a,b},mem_inter.mpr
          ⟨mem_filter.mpr ⟨in_pair p q n,by simp⟩,mem_filter.mpr ⟨in_pair p q n,by simp⟩⟩⟩
      omega
    simp only [star_none q,union_empty] at ht
    omega
  simp only [star_none p,empty_union] at ht
  omega

theorem meet_out (h : A ⊆ pairs S) (k : f.card = 2) (p : a ∈ f) (q : a ∉ S)
    (m : ∀ ⦃e⦄, e ∈ A → Meet e f) : A.card ≤ S.card-1 := by
  obtain ⟨b,_,rfl⟩ := second k p
  exact through_le (a:=b) h fun _ he =>
    (meet_pair.mp (m he)).resolve_left fun l => q ((mem_powersetCard.mp (h he)).1 l)

theorem adjacent (h : ∀ e ∈ A, e.card = 2) (k : Cluster A) (n : 1 < A.card) :
    ∃ a b x, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ {a,b} ∈ A ∧ {a,x} ∈ A := by
  obtain ⟨e,p⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨f,q,d⟩ := exists_mem_ne n e
  obtain ⟨a,l,r⟩ := k p q
  obtain ⟨b,fst,rfl⟩ := second (h e p) l
  obtain ⟨x,snd,rfl⟩ := second (h f q) r
  exact ⟨a,b,x,fst,snd,fun w => d (same_end.mpr w.symm),p,q⟩

theorem two_meet (h : e.card = 2) (n : b ≠ x)
    (p : Meet e {a,b}) (q : Meet e {a,x}) : a ∈ e ∨ e = {b,x} := by
  by_cases k : a ∈ e
  · exact .inl k
  exact .inr (eq_edge h ((meet_pair.mp p).resolve_left k) ((meet_pair.mp q).resolve_left k) n)

theorem cross_le (h : A ⊆ pairs S) (d : 1 ≤ S.card) (j : ∀ e ∈ B, e.card = 2)
    (p : Cross A B) (k : Cluster B) (n : 1 < B.card) : A.card ≤ S.card := by
  obtain ⟨a,b,x,_,_,w,f,g⟩ := adjacent j k n
  have hs : A ⊆ insert {b,x} (star S a) := by
    intro e he
    rcases two_meet (mem_powersetCard.mp (h he)).2 w (p he f) (p he g) with y|y
    · exact mem_insert_of_mem (mem_filter.mpr ⟨h he,y⟩)
    exact mem_insert.mpr (.inl y)
  have := (card_le_card hs).trans (card_insert_le ..)
  have := star_le S a
  omega

theorem Cluster.star_or_three (k : Cluster A) (h : ∀ e ∈ A, e.card = 2) :
    (∃ a, Through A a) ∨ A.card ≤ 3 := by
  by_cases n : 1 < A.card
  · obtain ⟨a,b,x,_,_,w,f,g⟩ := adjacent h k n
    by_cases y : Through A a
    · exact .inl ⟨a,y⟩
    unfold Through at y
    push Not at y
    obtain ⟨z,hz,d⟩ := y
    have t := (two_meet (h z hz) w (k hz f) (k hz g)).resolve_left d
    subst z
    have hs : A ⊆ {{a,b},{a,x},{b,x}} := by
      intro e he
      rcases two_meet (h e he) w (k he f) (k he g) with l|rfl
      · rcases meet_pair.mp (k he hz) with m|m
        · rw [eq_edge (h e he) l m (by grind)]
          simp
        rw [eq_edge (h e he) l m (by grind)]
        simp
      simp
    exact .inr ((card_le_card hs).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) 1)))
  exact .inr (by omega)

theorem Cluster.cap (k : Cluster A) (h : A ⊆ pairs S) :
    A.card ≤ max 3 (S.card-1) := by
  rcases k.star_or_three (fun _ he => (mem_powersetCard.mp (h he)).2) with ⟨a,p⟩|p
  · exact le_max_of_le_right (through_le h p)
  exact le_max_of_le_left p

end FracDenom.EdgeGrid
