/-
Opposite a constant on an available pair, only a pair rule using that position can remain.
-/
import FracDenom.MergerDouble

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


theorem Profile.fixed (p : Profile F x M) (h : M.src = ∅) : Fixed F x := by
  intro f
  apply not_loss.mp
  intro a
  have := p.two a
  simp [h] at this

theorem Trial.partner (p : Trial U t F) (r : Quad U x y u v) (q : Profile F x M)
    (av : Available F U x y) (h : Fixed F y) : y ∈ M.src := by
  by_contra hn
  obtain ⟨g,hg⟩ := reaches F x
  apply p.needed r.mx r.my r.xy av (f:=g) _ (fun _ => h _)
  intro σ
  have hv : ¬ Varies F x y g := fun a => hn (q.used p.toSystem a)
  exact (not_ne_iff.mp (fun he => hv ⟨σ,he⟩)).trans hg

theorem Trial.partner_size (p : Trial U t F) (hc : U.card = 4) (r : Quad U x y u v)
    (q : Profile F x M) (av : Available F U x y) (h : Fixed F y) : M.src.card = 2 := by
  by_contra hn
  have fail (f) (a : High F x y f) := p.needed r.mx r.my r.xy av a (fun _ => h _)
  rcases q.wide p.toSystem hc r.mx hn with e|⟨e,g|g⟩
  · exact fail (fun _ => Equiv.refl I) (fun _ => e _)
  · obtain ⟨f,hf,_⟩ := separate_marks p.size M M r.uv
    have ht : Tied F x M u v := .inr ⟨by simp [e,r.erase],by simp [e,r.erase],g⟩
    exact fail f (ht.high r.yu.symm r.yv.symm hf)
  obtain ⟨f,hf⟩ := align_one M r.uv
  exact fail f (g.three_high (e.trans r.erase) r.yu r.yv r.uv hf)

theorem Quad.omit_one (r : Quad U x y u v) (p : System U t F) (q : Profile F x M)
    (h : y ∉ M.src) : M.src = ∅ ∨ M.src = {u,v} := by
  rcases q.cases with ⟨e,_⟩|⟨b,_⟩
  · exact .inl e
  right
  apply eq_of_subset_of_card_le _ (by simpa [r.uv] using b)
  intro z hz
  have he := q.subset p hz
  rw [r.erase] at he
  exact (mem_insert.mp he).resolve_left (by rintro rfl; contradiction)

end FracDenom.Merger
