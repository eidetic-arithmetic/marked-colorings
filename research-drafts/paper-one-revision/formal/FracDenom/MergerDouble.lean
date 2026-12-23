/-
The four-position obstruction would have to include a pair rule.
-/
import FracDenom.MergerWide

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}
variable {D : X → Marks X I} {w a b : X}


theorem Trial.double (p : Trial U t F) (q : Book F D) (hc : U.card = 4) :
    ∃ x ∈ U, (D x).src.card = 2 := by
  by_contra! n
  let P (x : X) := (D x).src = U.erase x ∧ ModTwo F x (D x)
  obtain ⟨x,hx,y,hy,d,_,_,h⟩ :=
    common_type (fun _ => True) P hc.ge (by intros; exact .inl trivial)
  obtain ⟨u,v,r⟩ := quad_of_pair hc hx hy d
  have av : Available F U x y := by
    apply q.free p.toSystem d
    intro z hz e
    apply n z (mem_others.mp hz).2.2
    simp [e,d]
  by_cases e : P x
  · obtain ⟨g,h₁,h₂⟩ := separate_marks p.size (D x) (D y) r.uv
    have a := e.2.three_moves (q x) (e.1.trans r.erase) r.yu r.yv r.uv h₁
    have b := h.mp e
    exact p.excludes d a (b.2.three_moves (q y) (b.1.trans r.flip.erase) r.xu r.xv r.uv h₂)
  exact p.conflict hx hy d av (r.tied p.toSystem (q x) hc (n x hx) e)
    (r.flip.tied p.toSystem (q y) hc (n y hy) (mt h.mpr e))
    r.yu.symm r.yv.symm r.xu.symm r.xv.symm r.uv

omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem quad_last (hc : U.card = 4) (hx : x ∈ U) (hu : u ∈ U) (hv : v ∈ U)
    (d : u ≠ v) (e : u ≠ x) (g : v ≠ x) : ∃ y, Quad U x y u v := by
  have hn : x ∈ others U u v := mem_others.mpr ⟨e.symm,g.symm,hx⟩
  have hd := (pair_rest hu hv d).2.2
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((others U u v).erase x).card = 1 by
    rw [card_erase_of_mem hn]
    omega)
  have hb := mem_erase.mp (show y ∈ (others U u v).erase x by simp [hy])
  have hv' := mem_others.mp hb.2
  refine ⟨y,?_,hb.1.symm,e.symm,g.symm,hv'.1,hv'.2.1,d⟩
  have h := reconstruct hu hv d
  rw [← insert_erase hn,hy] at h
  rw [← h]
  ext
  simp only [mem_insert,mem_singleton]
  grind

end FracDenom.Merger
