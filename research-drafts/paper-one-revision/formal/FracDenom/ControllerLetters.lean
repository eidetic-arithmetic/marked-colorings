/-
A name for each undesignated letter, and the two-name reduction on sets of marks.
-/
import FracDenom.ControllerAux
import FracDenom.MergerPositions

open Finset SimpleGraph
namespace FracDenom.Controller

open Witness Merger
open scoped Classical
variable {X I : Type} [Fintype I]
variable {M : Marks X I} {U : Finset X}
variable {x y : X} {v w : X → I} {i j k : I} {f : Frame X I}


abbrev Ordinary (M : Marks X I) := (z : M.src) × {a : I // a ≠ M.letter z}

noncomputable def ordinary (M : Marks X I) (v : X → I) : Finset (Ordinary M) :=
  univ.filter fun z => v z.1 = z.2.val

noncomputable def present (M : Marks X I) (v : X → I) : Finset M.src :=
  univ.filter fun z => v z = M.letter z

theorem budget (M : Marks X I) :
    Fintype.card (Ordinary M) = M.src.card * (Fintype.card I-1) := by
  simp only [Ordinary,Fintype.card_sigma,ne_eq,Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  simp

theorem original (M : Marks X I) (v : X → I) :
    (ordinary M v).card + (present M v).card = M.src.card := by
  have h : (ordinary M v).card = (univ \ present M v).card := by
    refine card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro z hz
      have e := (mem_filter.mp hz).2
      simp [present,e,z.2.property]
    · rintro ⟨a,b⟩ h ⟨d,e⟩ g rfl
      simp only [ordinary,mem_filter] at h g
      have hb : b=e := Subtype.ext (h.2.symm.trans g.2)
      rw [hb]
    intro z hz
    have e : v z ≠ M.letter z := by simpa [present] using hz
    exact ⟨⟨z,v z,e⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  rw [h,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_coe]

structure Extra (M : Marks X I) where
  names : Finset M.src → Finset (Fin (M.src.card-2))
  count : ∀ A, (names A).card = min (M.src.card-2) (A.card-1)
  safe : ∀ A B, Disjoint A B → Disjoint (names A) (names B)

omit [Fintype I] in
theorem extra (h : 2 ≤ M.src.card) : Nonempty (Extra M) := by
  let e : M.src ≃ Descent.Names (M.src.card-2) :=
    Fintype.equivOfCardEq (by simp [Descent.Names]; omega)
  obtain ⟨H,q,k⟩ := simultaneous (M.src.card-2)
  exact ⟨fun A => H (A.map e.toEmbedding),fun A => by rw [q,card_map],
    fun A B d => k _ _ ((disjoint_map e.toEmbedding).mpr d)⟩

end FracDenom.Controller
