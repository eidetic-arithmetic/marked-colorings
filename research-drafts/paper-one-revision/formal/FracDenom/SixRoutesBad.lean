/-
Bad pairs do not form a three-edge path. A bad triangle isolates a complete crossing pattern.
-/
import FracDenom.SixRoutesGrid

open Finset
namespace FracDenom.SixRoutes

open Triples FourPairs
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end between)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {w c r : V} {J R : Finset (Finset V)} {l m : Finset V}


structure Law (U : Finset V) (J : Finset (Finset V)) : Prop where
  six : U.card = 6
  sub : J ⊆ pairs U
  endGood : ∀ ⦃a b c x⦄, {a,b} ∈ pairs U → {b,c} ∈ pairs U → {c,x} ∈ pairs U →
    Disjoint ({a,b} : Finset V) {c,x} → {a,b} ∉ J → {b,c} ∉ J → {c,x} ∈ J

def Found (J : Finset (Finset V)) := ∃ R ⊆ J, Linked R
def SomePair (U : Finset V) (J : Finset (Finset V)) :=
  ∀ ⦃e⦄, e ∈ tri U → ∃ f ∈ J, f ⊆ e

theorem Law.outside (p : Law U J) (m : {a,b} ∈ pairs U) (n : {b,c} ∈ pairs U)
    (q : a ≠ c) (f : {a,b} ∉ J) (g : {b,c} ∉ J) (x' : x ∈ U)
    (l : x ≠ a) (r : x ≠ b) (s : x ≠ c) : {c,x} ∈ J := by
  have h : b ≠ c := by
    have := size n
    rintro rfl; simp at this
  exact p.endGood m n (in_pair (down n (by simp)) x' s.symm)
    (by simp [q.symm,h.symm,l,r]) f g

theorem Law.crossing (p : Law U J) (h : T ∈ tri U) (k : ∀ f ∈ J, ¬ f ⊆ T) :
    between T (U \ T) ⊆ J := by
  intro e he
  obtain ⟨c,l,x,v,rfl⟩ := endpoints he
  obtain ⟨a,b,n,q⟩ := card_eq_two.mp (size (drop (size h) l))
  obtain ⟨u,r⟩ := mem_erase.mp (show a ∈ T.erase c by simp [q])
  obtain ⟨w,s⟩ := mem_erase.mp (show b ∈ T.erase c by simp [q])
  obtain ⟨y,j⟩ := mem_sdiff.mp v
  exact p.outside (in_pair (down h r) (down h s) n) (in_pair (down h s) (down h l) w)
    u (fun i => k _ i (by simp [insert_subset_iff,r,s]))
      (fun i => k _ i (by simp [insert_subset_iff,s,l])) y (by grind) (by grind) (by grind)

theorem Law.triangle (p : Law U J) (h : T ∈ tri U) (k : ∀ f ∈ J, ¬ f ⊆ T) :
    ∃ R ⊆ J, Route U R := by
  have g : Split T (U \ T) := ⟨size h,by rw [card_sdiff_of_subset (down h),p.six,size h],
    sdiff_disjoint.symm⟩
  have t := g.regular.toRoute
  rw [union_sdiff_of_subset (down h)] at t
  exact ⟨_,p.crossing h k,t⟩

theorem five (s : S.card = 5) (h : pairs S ⊆ J) : Found J := by
  obtain ⟨x,k⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,v⟩ := card_eq_four.mp
    (show (S.erase x).card = 4 by rw [card_erase_of_mem k,s])
  obtain ⟨u,i⟩ := mem_erase.mp (show a ∈ S.erase x by simp [v])
  obtain ⟨l,j⟩ := mem_erase.mp (show b ∈ S.erase x by simp [v])
  obtain ⟨r,o⟩ := mem_erase.mp (show c ∈ S.erase x by simp [v])
  obtain ⟨t,y⟩ := mem_erase.mp (show d ∈ S.erase x by simp [v])
  refine ⟨{{a,b},{c,d},{a,x},{b,c},{d,x}},?_,link_five ?_ ?_ ?_ ?_ ?_⟩
  · exact insert_subset (h (in_pair i j ab)) (insert_subset (h (in_pair o y cd))
      (insert_subset (h (in_pair i k u)) (insert_subset (h (in_pair j o bc))
        (singleton_subset_iff.mpr (h (in_pair y k t))))))
  all_goals simp only [disjoint_insert_left,disjoint_singleton_left,mem_insert,mem_singleton]
  all_goals grind

end FracDenom.SixRoutes
