/-
The cube of independent choices in blocks and its singleton weights.
-/
import FracDenom.WholePacking

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}

noncomputable def cube (L : Finset X → Finset Ω) (v : U → I → X) (d : U → I) := L (input v d)

theorem system (p : Color I t κ m L) (q : Packing κ m g v) :
    Merger.System univ t (cube L v) := by
  refine ⟨p.size,p.names,fun _ => p.lists (q.panel _),?_,?_⟩
  · intro d e n
    refine p.apart (q.panel d) (q.panel e) (disjoint_left.mpr ?_)
    intro z h k
    obtain ⟨u,rfl⟩ := mem_input.mp h
    obtain ⟨w,t⟩ := mem_input.mp k
    obtain ⟨rfl,u⟩ := q.inj t
    exact n _ (mem_univ _) u.symm
  exact fun d e n => congrArg _ (funext fun u => n u (mem_univ u))

omit [Fintype I] [Fintype Ω] in
theorem mixed (v : U → I → X) (f : Frame U I) (S : Finset U) (i j : I) (z : X) :
    z ∈ input v (Witness.mix f S i j) ↔
      (∃ x ∈ S, col v f x i = z) ∨ (∃ x ∉ S, col v f x j = z) := by
  rw [mem_input]
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : x ∈ S
    · exact .inl ⟨x,h,by simp [col,Witness.mix,h]⟩
    exact .inr ⟨x,h,by simp [col,Witness.mix,h]⟩
  rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩) <;> exact ⟨x,by simp [col,Witness.mix,h]⟩

omit [Fintype I] [Fintype Ω] in
theorem Packing.replace (q : Packing κ m g v) (f : Frame U I) (x : U) (i j : I) :
    input v (Witness.mix f {x} i j) = replaceAt (rows v f) (col v f x) i j := by
  ext z
  rw [mixed,replaceAt,mem_insert,mem_erase,mem_rows]
  simp only [mem_singleton]
  constructor
  · rintro (⟨u,rfl,h⟩|⟨u,n,rfl⟩)
    · exact .inl h.symm
    exact .inr ⟨fun y => n (q.inj_col y).1,u,rfl⟩
  rintro (rfl|⟨n,u,rfl⟩)
  · exact .inl ⟨x,rfl,rfl⟩
  exact .inr ⟨u,fun h => n (by rw [h]),rfl⟩

theorem Packing.one (q : Packing κ m g v) (L : Finset X → Finset Ω) (x : U) (f : Frame U I) :
    Merger.one (cube L v) x f = Panels.score L (rows v f) (col v f x) := by
  unfold Merger.one Merger.face Panels.score cube
  simp only [q.replace]

theorem gap (p : Color I t κ m L) (q : Packing κ m g v) (h : g x = g y) (f : Frame U I) :
    Merger.one (cube L v) x f ≤ Merger.one (cube L v) y f+1 := by
  by_cases d : x = y
  · rw [d]; omega
  rw [q.one,q.one]
  exact Panels.compare p (q.board f) (q.at_key f h) (q.path f y) (q.apart f d)

end FracDenom.Whole
