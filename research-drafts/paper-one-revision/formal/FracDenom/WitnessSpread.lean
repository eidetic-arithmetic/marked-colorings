/-
At a distributed minimum the equal nonzero triple is impossible on every cut.
-/
import FracDenom.WitnessCollision

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


omit [Fintype I] in
theorem Spread.other (a : Spread (marks W f) f) (i : I) :
    ∃ x j, tag W f {x} = some j ∧ i ≠ j := by
  obtain ⟨j,k,hn,⟨x,hx⟩,⟨y,hy⟩⟩ := a
  by_cases h : i=j
  · exact ⟨y,k,mem_pile.mp hy,h.symm ▸ hn⟩
  exact ⟨x,j,mem_pile.mp hx,h⟩

theorem Low.three (p : Low L W m f) (a : Spread (marks W f) f) : Fintype.card I = 3 := by
  obtain ⟨i,j,h,⟨x,hx⟩,⟨y,hy⟩⟩ := a
  have he : x ≠ y := by rintro rfl; exact h (exclusive hx hy)
  have q := p.join (S:={x}) (T:={y}) (by simp [he])
  exact q.three (mem_pile.mp hx) (mem_pile.mp hy) h

theorem Low.no_triple (p : Low L W m f) (a : Spread (marks W f) f) (d : Disjoint S T)
    (hs : tag W f S = some i) (ht : tag W f T = some i) : tag W f (S ∪ T) ≠ some i := by
  obtain ⟨x,j,he,hij⟩ := a.other i
  by_cases hx : x ∈ S
  · exact p.collision d hs ht hx he hij
  by_cases hy : x ∈ T
  · rw [union_comm]
    exact p.collision d.symm ht hs hy he hij
  intro hu
  have hd : Disjoint (S ∪ T)ᶜ T := by
    rw [Finset.disjoint_left]
    exact fun y h g => mem_compl.mp h (mem_union_right S g)
  have eq : (S ∪ T)ᶜ ∪ T = Sᶜ := by
    ext y
    by_cases h : y ∈ T
    · simp [h,Finset.disjoint_right.mp d h]
    simp [h]
  have h := p.collision hd ((p.compl _).trans hu) ht
    (x:=x) (by simp [hx,hy]) he hij
  rw [eq,p.compl,hs] at h
  exact h rfl

end FracDenom.Witness
