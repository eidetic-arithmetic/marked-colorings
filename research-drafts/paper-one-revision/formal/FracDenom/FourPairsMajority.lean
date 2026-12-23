/-
Opposite pairs read the majority case at ordinary demand.
-/
import FracDenom.FourPairsDivision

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


theorem single_meet (s : e ⊆ S) (d : Disjoint S T) (f' : f ∈ pairs T) (z : V) :
    ¬ f ⊆ insert z e := by
  intro l
  have k : f ⊆ {z} := by
    intro u i
    exact mem_singleton.mpr ((mem_insert.mp (l i)).resolve_right fun t =>
      disjoint_left.mp d (s t) (down f' i))
  have := card_le_card k
  rw [size f',card_singleton] at this
  omega

theorem row_of_majority (p : Plain W M F d) (l : i ∈ M) (g : Majority W (F i) T) :
    Row (W \ T) T (M.erase i) F := by
  refine ⟨by rw [card_sdiff_of_subset (down g.base),size g.base,p.letters],
    size g.base,sdiff_disjoint,by rw [card_erase_of_mem l,p.three],
    fun _ m => (p.full _ (mem_erase.mp m).2).meet,?_⟩
  intro e h z k
  have v : e ∈ pairs W := mem_powersetCard.mpr ⟨(down h).trans sdiff_subset,size h⟩
  have n : z ∉ e := fun i => (mem_sdiff.mp (down h i)).2 k
  obtain ⟨j,t,u⟩ := p.use (tri_add v (down g.base k) n)
  refine ⟨j,mem_erase.mpr ⟨?_,t⟩,u⟩
  rintro rfl
  obtain ⟨f,r,b⟩ := g.rule u
  exact single_meet (down h) sdiff_disjoint r z b

theorem Division.left (p : Division S T C F x i j) : i ∈ C := by simp [p.index]
theorem Division.right (p : Division S T C F x i j) : j ∈ C := by simp [p.index]

theorem Division.pair_off (p : Division S T C F x i j) (k : y ∈ S) (n : y ≠ x)
    (t : z ∈ T) (h : o ∈ C) : ∃ e ∈ pairs S, y ∉ e ∧ insert z e ∈ F o := by
  have g := p.member
  have v : (S.erase x).card = 3 := by rw [card_erase_of_mem g,p.four]
  have l : y ∈ S.erase x := mem_erase.mpr ⟨n,k⟩
  have r : o = i ∨ o = j := by simpa only [p.index,mem_insert,mem_singleton] using h
  rcases r with rfl|rfl
  · obtain ⟨w,b,m⟩ := exists_mem_ne (show 1 < (S.erase x).card by omega) y
    have a := in_pair g (mem_erase.mp b).2 (mem_erase.mp b).1.symm
    exact ⟨_,a,by simp [n,m.symm],(p.rule a t h).mpr (by simp)⟩
  let f := (S.erase x).erase y
  have a : f ∈ pairs S := mem_powersetCard.mpr
    ⟨(erase_subset ..).trans (erase_subset ..),by unfold f; rw [card_erase_of_mem l,v]⟩
  exact ⟨f,a,by simp [f],(p.rule a t h).mpr (by simp [f])⟩

theorem ordinary_majority (p : Plain W M F d) (l : i ∈ M) (g : Majority W (F i) T) :
    TwoSides W M F := by
  obtain ⟨x,j,o,k⟩ := (row_of_majority p l g).divide
  let S := (W \ T).erase x
  have h : S ∈ tri W := mem_powersetCard.mpr ⟨(erase_subset ..).trans sdiff_subset,
    by unfold S; rw [card_erase_of_mem k.member,k.four]⟩
  have a := mem_erase.mp k.right
  refine ⟨S,h,T,g.base,Disjoint.mono_left (erase_subset ..) sdiff_disjoint,
    o,a.2,i,l,a.1,?_,?_⟩
  · intro e b z v u m n
    have f : e ∈ pairs (W \ T) := mem_powersetCard.mpr ⟨(down b).trans (erase_subset ..),size b⟩
    have t : u ≠ i := by
      rintro rfl
      obtain ⟨f',r,h'⟩ := g.rule n
      exact single_meet (down f) sdiff_disjoint r z h'
    have w := (k.rule f v (mem_erase.mpr ⟨t,m⟩)).mp n
    simpa [show x ∉ e from fun s => (mem_erase.mp (down b s)).1 rfl] using w
  intro e b z v u m n
  by_contra t
  obtain ⟨y,r,j'⟩ := not_subset.mp (show ¬T ⊆ e by
    intro e'
    have w := card_le_card e'
    rw [size g.base,size b] at w
    omega)
  obtain ⟨q,f⟩ := mem_erase.mp v
  obtain ⟨P,c,s,h'⟩ := k.pair_off f q r (mem_erase.mpr ⟨t,m⟩)
  have g' : Disjoint e P := Disjoint.mono (down b) (down c) sdiff_disjoint.symm
  have w : y ≠ z := by rintro rfl; exact (mem_sdiff.mp f).2 r
  exact ((p.full u m).meet n h').not_disjoint (by simp [j',s,w,g'])

end FracDenom.FourPairs
