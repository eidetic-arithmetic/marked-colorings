/-
A saturated six-letter split for every cover with at least seven low letters.
-/
import FracDenom.FourPairsFront

open Finset
namespace FracDenom.FourPairs

open Triples OpenPaths TripleLoad
open EdgeGrid (pairs in_pair star_card eq_edge Meet meet_pair Cluster Through adjacent two_meet second same_end)
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}
variable {d : V → ℕ} {m h n : ℕ}
variable {C D : Finset I} {o r : I} {w : V}
variable {R : Finset I}


theorem Both.test (p : Both W M F d x S T C D) (v : Division (insert x S) T C F y i j) :
    Test M F d ((insert x S).erase y) T := by
  intro a h b k
  have z : ((insert x S).erase y).card = 3 := by rw [card_erase_of_mem v.member,p.left4]
  obtain ⟨c,r,n,u⟩ := fresh z.ge a x
  obtain ⟨w,l,m⟩ := exists_mem_ne (by rw [size p.right]; decide : 1 < T.card) b
  refine ⟨c,r,n,w,l,m,?_⟩
  by_cases o : a = x
  · subst a
    exact p.marked_pair v k (in_pair h r n.symm) (by simp) (in_pair k l m.symm)
  have s := (mem_insert.mp (mem_erase.mp h).2).resolve_left o
  have t := (mem_insert.mp (mem_erase.mp r).2).resolve_left u
  have q := Disjoint.mono (p.sole (in_pair s t n.symm) k)
    (p.flip.sole (in_pair k l m.symm) s) p.sep'
  rw [disjoint_iff_inter_eq_empty.mp q,card_empty]
  exact Nat.zero_le _

theorem Both.keep (p : Both W M F d x S T C D) (v : Division (insert x S) T C F y i j)
    (n : y ≠ x) : Reading W M F d ((insert x S).erase y) T (insert j D) := by
  have l := (erase_subset y _).trans (insert_subset p.mark (down p.left))
  have e := union_subset l (down p.right)
  refine ⟨mem_powersetCard.mpr ⟨l,by rw [card_erase_of_mem v.member,p.left4]⟩,
    p.right,Disjoint.mono_left (erase_subset ..) p.parts,insert_subset (p.sub v.right) p.flip.sub,
    ?_,p.front v,?_,p.test v⟩
  · rw [card_insert_of_notMem (disjoint_left.mp p.sep' v.right),p.flip.two,p.amount e]
    simp [n.symm]
  intro f k z h
  obtain ⟨a,b⟩ := p.back (mem_erase.mp h).2 k
  exact ⟨a,b.trans (subset_insert ..)⟩

theorem Both.reading (p : Both W M F d x S T C D) :
    ∃ P Q R, Reading W M F d P Q R := by
  obtain ⟨y,i,j,v⟩ := p.row.divide
  by_cases h : y = x
  · subst y
    obtain ⟨z,o,r,q⟩ := p.flip.row.divide
    by_cases n : z = x
    · subst z; exact ⟨_,_,_,p.omit v q⟩
    exact ⟨_,_,_,p.flip.keep q n⟩
  exact ⟨_,_,_,p.keep v h⟩

theorem read (p : Load W M F d) : ∃ S T R, Reading W M F d S T R := by
  rcases p.options with ⟨h,_⟩|⟨h,w⟩
  · exact read_zero p h
  obtain ⟨x,S,T,v⟩ := (show Seven W M F d from ⟨p,w,h⟩).pair
  exact (show Both W M F d x S T (occ M F S) (occ M F T) from ⟨v,rfl,rfl⟩).reading

end FracDenom.FourPairs
