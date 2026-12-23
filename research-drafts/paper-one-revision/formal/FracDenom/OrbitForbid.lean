/-
Exact palette spectrum with any set of indices disabled.
-/
import FracDenom.OrbitInsert

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

theorem retained [Nonempty I] (F : Fold (trial p D E) Ω (fold p b)) (hn : Fintype.card Ω = size p b)
    (w : ExceptionAt D E) (o : Ω) (ho : ∀ x X, o ∈ F.colors (enter E x X) ↔ 0 ∈ (X w.val).val) :
    o ∈ F.colors (.inr w) := by
  let H := fun i => F.colors (inserted p w i)
  obtain ⟨u,hu⟩ := census p.rank H (fun _ => F.size _)
    (fun _ _ h => F.separate (inserted_hom w h)) hn
  have hc : p.h-1 ≤ uses H o := by rw [hu]; split <;> omega
  have hs : univ.filter (fun i => o ∈ H i) ⊆ arc (p.h-1) (0:Site p) := by
    intro i hi
    have hm := (mem_filter.mp hi).2
    by_cases he : i = 0
    · rw [he]; exact self_mem (by have := p.rank; omega) _
    unfold H at hm
    rwa [inserted,ite_eq_right he,ho,setting_short] at hm
  have he := Finset.eq_of_subset_of_card_le hs
    (le_trans (arc_card (by have := p.left.room; omega) _).le hc)
  have hh := mem_filter.mp (he.symm ▸ self_mem
    (by have := p.rank; omega : 0 < p.h-1) (0:Site p) :
    0 ∈ univ.filter (fun i => o ∈ H i))
  simpa [H,inserted_zero] using hh.2

theorem enabled [Fintype I] [Nonempty I] (F : Fold (trial p D E) Ω (fold p b))
    (hn : Fintype.card Ω = size p b) : (∃ k, D k = b) ∧ b ∉ E := by
  let U := F.pull (H := graph p D) (fun X => enter E X.1 X.2) (fun _ _ => enter_hom E)
  obtain ⟨k,hk,e,he⟩ := identifies U hn (fun X => congrArg F.colors (enter_pair E X))
  refine ⟨⟨k,hk⟩,fun hb => ?_⟩
  let w : ExceptionAt D E := ⟨k,hk.symm ▸ hb⟩
  obtain ⟨o,ho⟩ := e.surjective 0
  have hh (x X) : o ∈ F.colors (enter E x X) ↔ 0 ∈ (X w.val).val := by
    have hu := he o x X
    rw [ho] at hu
    exact hu
  obtain ⟨x,X,hd,hx⟩ := inserted_neighbor p w
  exact Finset.disjoint_left.mp (F.separate hd) (retained F hn w o hh) ((hh x X).mpr hx)

theorem available (p : Band) (k : I) (he : D k ∉ E) :
    HasFold (trial p D E) (fold p (D k)) (size p (D k)) := by
  have hl (v : Entry p D E) : fold p (D k) ≤ (largeAt k v).card := by
    rcases v with ⟨_,X⟩|w
    · exact (X k).property.ge
    have hh : k ≠ w.val := by rintro rfl; exact he w.property
    rw [largeAt,ite_eq_right hh,gain_size]
    omega
  obtain ⟨F,-⟩ := Fold.trim _ hl (G := trial p D E) (fun _ _ h => h.2.2.1 k)
  exact ⟨_,inferInstance,ZMod.card _,⟨F⟩⟩

theorem enabled_iff [Fintype I] [Nonempty I] :
    HasFold (trial p D E) (fold p b) (size p b) ↔ (∃ k, D k = b) ∧ b ∉ E := by
  classical
  constructor
  · rintro ⟨_,_,hn,⟨F⟩⟩
    exact enabled F hn
  rintro ⟨⟨k,rfl⟩,he⟩
  exact available p k he

end FracDenom.Orbit
