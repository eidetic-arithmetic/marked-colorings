/-
A centered top family. Each remaining color is read on a complementary pair.
-/
import FracDenom.FourPairsMajority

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


structure Hub (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) (d : V → ℕ)
    (i : I) (x : V) (S T : Finset V) : Prop extends Plain W M F d where
  mem : i ∈ M
  root : Root W (F i) x T
  other : S ∈ tri W
  sep : Disjoint S T
  out : x ∉ S

theorem plain_hub (p : Plain W M F d) (l : i ∈ M) (g : Root W (F i) x T) :
    ∃ S, Hub W M F d i x S T := by
  refine ⟨W \ insert x T,p,l,g,mem_powersetCard.mpr ⟨sdiff_subset,?_⟩,
    Disjoint.mono_right (subset_insert ..) sdiff_disjoint,by simp⟩
  rw [card_sdiff_of_subset (insert_subset g.center (down g.base)),
    card_insert_of_notMem g.off,size g.base,p.letters]

variable {x' : V}

theorem Hub.two (p : Hub W M F d i x S T) : (M.erase i).card = 2 := by
  rw [card_erase_of_mem p.mem,p.three]

theorem Hub.free (p : Hub W M F d i x S T) (h : e ∈ tri W) (k : x ∉ e) (l : Meet e S) :
    ∃ j ∈ M.erase i, e ∈ F j := by
  obtain ⟨j,r,g⟩ := p.use h
  refine ⟨j,mem_erase.mpr ⟨?_,r⟩,g⟩
  rintro rfl
  obtain rfl := (p.root.rule g).resolve_right (fun v => k v.1)
  exact l.not_disjoint p.sep.symm

theorem Hub.base (p : Hub W M F d i x S T) (k : z ∈ S) :
    ∃ j ∈ M.erase i, insert x (S.erase z) ∈ F j := by
  obtain ⟨j,l,a⟩ := p.use (tri_add (tri_del p.other k) p.root.center
    (show x ∉ S.erase z by simp [p.out]))
  refine ⟨j,mem_erase.mpr ⟨?_,l⟩,a⟩
  rintro rfl
  rcases p.root.rule a with h|⟨_,t⟩
  · exact p.root.off (h ▸ mem_insert_self ..)
  exact t.not_disjoint (disjoint_insert_left.mpr ⟨p.root.off,
    Disjoint.mono_left (erase_subset ..) p.sep⟩)

theorem Hub.cross (p : Hub W M F d i x S T) (k : z ∈ S) (v : e ∈ pairs T) :
    Disjoint (insert z e) (insert x (S.erase z)) := by
  have a : x ≠ z := fun w => p.out (w.symm ▸ k)
  have b : x ∉ e := fun h => p.root.off (down v h)
  have g := Disjoint.mono (down v) (erase_subset z S) p.sep.symm
  simp [a,b,g]

theorem flip (h : S.card = 3) (n : a ∈ S) (k : b ∈ S) (m : a ≠ b) :
    ∃ y ∈ S, y ≠ a ∧ y ≠ b ∧ S.erase y = {a,b} := by
  obtain ⟨y,g,r,v⟩ := pair_third h (card_pair m) (by simp [insert_subset_iff,n,k])
  exact ⟨y,g,by grind,by grind,eq_of_subset_of_card_le
    (fun z j => (mem_insert.mp (show z ∈ insert y {a,b} by rw [← v]; exact (mem_erase.mp j).2)).resolve_left (mem_erase.mp j).1)
    (by rw [card_pair m,card_erase_of_mem g,h])⟩

theorem Hub.lock (p : Hub W M F d i x S T) (k : z ∈ S) (v : e ∈ pairs T)
    (h : j ∈ M.erase i) (l : o ∈ M.erase i) (n : o ≠ j)
    (g : insert x (S.erase z) ∈ F j) :
    insert z e ∈ F o := by
  have a : e ∈ pairs W := mem_powersetCard.mpr
    ⟨(down v).trans (down p.root.base),size v⟩
  have b : z ∉ e := fun w => disjoint_left.mp p.sep k (down v w)
  obtain ⟨r,u,f⟩ := p.free (tri_add a (down p.other k) b)
    (by simp [show x ≠ z from fun w => p.out (w.symm ▸ k),
      show x ∉ e from fun w => p.root.off (down v w)]) ⟨z,mem_insert_self ..,k⟩
  have s : r ≠ j := by
    rintro rfl
    exact ((p.full _ (mem_erase.mp u).2).meet f g).not_disjoint (p.cross k v)
  exact two_same p.two u l h s n ▸ f

end FracDenom.FourPairs
