/-
Two-sided certificates expressed by saturation and two witnesses through each crossing pair.
-/
import FracDenom.FourPairsRows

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


def Single (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ) (R : Finset I)
    (S T : Finset V) :=
  ∀ ⦃e⦄, e ∈ pairs S → ∀ ⦃z⦄, z ∈ T →
    (occ M F (insert z e)).card = need d (insert z e) ∧ occ M F (insert z e) ⊆ R

def Test (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    (S T : Finset V) :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ T → ∃ c ∈ S, c ≠ a ∧ ∃ y ∈ T, y ≠ b ∧
    (occ M F {b,a,c} ∩ occ M F {a,b,y}).card ≤ d a + d b

structure Reading (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    (S T : Finset V) (R : Finset I) : Prop where
  left : S ∈ tri W
  right : T ∈ tri W
  sep : Disjoint S T
  sub : R ⊆ M
  total : R.card = 2 + ∑ x ∈ S ∪ T, d x
  first : Single M F d R S T
  second : Single M F d R T S
  check : Test M F d S T

theorem Test.symm (h : Test M F d S T) : Test M F d T S := by
  intro a i b j
  obtain ⟨u,l,n,w,r,v,e⟩ := h j i
  exact ⟨w,r,v,u,l,n,by rwa [inter_comm,add_comm]⟩

theorem Reading.swap (p : Reading W M F d S T R) : Reading W M F d T S R :=
  ⟨p.right,p.left,p.sep.symm,p.sub,by rw [union_comm,p.total],p.second,p.first,p.check.symm⟩

theorem one_occ (p : Load W M F d) (s : S ∈ tri W) (t : T ∈ tri W) (b : Disjoint S T)
    (c : OneSide M F S T i) (k : e ∈ pairs S) (l : z ∈ T) :
    occ M F (insert z e) = {i} ∧ need d (insert z e) = 1 := by
  have h : insert z e ∈ tri W := tri_add
    (mem_powersetCard.mpr ⟨(down k).trans (down s),size k⟩) (down t l)
    (fun u => disjoint_left.mp b (down k u) l)
  have g : occ M F (insert z e) ⊆ {i} := by
    intro j r
    obtain ⟨o,w⟩ := occ_iff.mp r
    exact mem_singleton.mpr (c k l o w)
  have v := p.meet h
  have u : 1 ≤ need d (insert z e) := Nat.le_add_right ..
  have w := eq_of_subset_of_card_le g (by rw [card_singleton]; omega)
  rw [w,card_singleton] at v
  exact ⟨w,le_antisymm v u⟩

theorem from_one (p : Load W M F d) (s : S ∈ tri W) (t : T ∈ tri W) (b : Disjoint S T)
    (c : OneSide M F S T i) (k : i ∈ R) : Single M F d R S T := by
  intro e f z g
  obtain ⟨a,u⟩ := one_occ p s t b c f g
  rw [a,card_singleton,u]
  exact ⟨rfl,singleton_subset_iff.mpr k⟩

theorem one_test (p : Load W M F d) (s : S ∈ tri W) (t : T ∈ tri W) (b : Disjoint S T)
    (c : OneSide M F S T i) (u : OneSide M F T S j) (n : i ≠ j) : Test M F d S T := by
  intro a h z l
  obtain ⟨y,w,m⟩ := exists_mem_ne (by rw [size s]; decide : 1 < S.card) a
  obtain ⟨v,k,r⟩ := exists_mem_ne (by rw [size t]; decide : 1 < T.card) z
  refine ⟨y,w,m,v,k,r,?_⟩
  rw [(one_occ p s t b c (in_pair h w m.symm) l).1,
    (one_occ p t s b.symm u (in_pair l k r.symm) h).1]
  simp [n.symm]

theorem read_one (p : Load W M F d) (s : S ∈ tri W) (t : T ∈ tri W) (b : Disjoint S T)
    (m : i ∈ M) (l : j ∈ M) (n : i ≠ j) (c : OneSide M F S T i) (u : OneSide M F T S j)
    (v : ∑ x ∈ S ∪ T, d x = 0) : Reading W M F d S T {i,j} :=
  ⟨s,t,b,by simp [insert_subset_iff,m,l],by rw [card_pair n,v],
    from_one p s t b c (by simp),from_one p t s b.symm u (by simp),one_test p s t b c u n⟩

theorem read_zero (p : Load W M F d) (l : ∑ x ∈ W, d x = 0) :
    ∃ S T R, Reading W M F d S T R := by
  have k : TwoSides W M F := by
    have g := (p.zero l).small
    have a := p.wide
    by_cases w : W.card = 8
    · exact (p.zero l).eight w
    exact ordinary (show Plain W M F d from ⟨p,by omega,l⟩)
  obtain ⟨S,s,T,t,b,i,m,j,h,n,c,u⟩ := k
  have e := sum_le_sum_of_subset (f:=d) (union_subset (down s) (down t))
  exact ⟨_,_,_,read_one p s t b m h n c u (by omega)⟩

end FracDenom.FourPairs
