/-
The three pair lists identify the exceptional triangle in a second copy.
-/
import FracDenom.DoublingPool

open Finset
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t : ℕ} {Ω : Type} [Fintype Ω]
variable {Z e f : Finset (Fin (2*c))} {a b i : Fin (2*c)} {o : Ω}
variable {l : Ω → Option (Fin (2*c) ⊕ Fin c)}
variable {F H : Finset (Fin (2*c)) → Finset Ω}

variable {U : Finset (Letters c)} {m : Ω → Label c}
variable {J : Finset (Letters c) → Finset Ω}

theorem identify (w : U.card = 3) (q : Rule k Z l) (g : Follows Z l F)
    (h : ∀ e ∈ pairs U, o ∈ F e) : U = Z := by
  have v : l o = none := by
    cases r : l o with
    | none => rfl
    | some j =>
      cases j with
      | inr a => exact (q.never o a r).elim
      | inl a =>
        obtain ⟨e,he,u⟩ := away w a
        rcases g (mem_powersetCard.mp he).2 (h e he) with ⟨x,y,d⟩|⟨d,-⟩
        · rw [r] at d
          have j : a = x := by simpa using d
          exact (u (j.symm ▸ y)).elim
        simp [r] at d
  refine eq_of_subset_of_card_le ?_ (by rw [w,q.three])
  intro x hx
  obtain ⟨e,he,t⟩ := through w hx
  rcases g (mem_powersetCard.mp he).2 (h e he) with ⟨_,_,d⟩|⟨-,d⟩
  · simp [v] at d
  exact d t

theorem pool_eq (d : ∀ e ∈ pairs Z, F e = H e) : pool Z F = pool Z H := by
  unfold pool
  rw [biUnion_congr rfl d]

theorem Rule.read (q : Rule k Z l) (hc : 3 ≤ c) (n : Fintype.card Ω + 2 = 2*c*(k+1))
    (p : Coloring k F) (g : Follows Z l F)
    (ph : Coloring k H) (gh : Follows Z l H) (pj : Coloring k J)
    (s : ∀ e ∈ pairs Z, ∀ f : Finset (Letters c), f.card = 2 → Disjoint e f →
      Disjoint (J e) (H f)) :
    ∃ m, Rule k Z m ∧ Follows Z m J ∧ pool Z J = pool Z F := by
  have d (e) (he : e ∈ pairs Z) : J e = F e := by
    have a := (mem_powersetCard.mp he).2
    rw [q.exact (F:=F) a (inside he) (p.size e a) (g a)]
    refine q.exact (F:=J) a (inside he) (pj.size _ a) ?_
    intro u hu
    exact q.cross hc ph gh a fun f w r => disjoint_left.mp (s e he f w r) hu
  obtain ⟨m,h,k⟩ := pj.rule hc n
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (tags l none).card by rw [q.single]; decide)
  have b (e) (he : e ∈ pairs Z) : u ∈ J e := by
    rw [d e he]; exact q.shared p g (mem_tags.mp hu) he
  have r := identify q.three k.1 k.2 b
  exact ⟨h,r.symm ▸ k.1,r.symm ▸ k.2,pool_eq d⟩

end FracDenom.Doubling
