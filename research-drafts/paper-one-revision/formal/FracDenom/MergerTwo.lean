/-
Two constant positions together with a pair rule force two avoidable matches on the same two positions.
-/
import FracDenom.MergerPartner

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


theorem Profile.tied_pair (p : Profile F x M) (h : M.src = {u,v}) (d : u ≠ v) :
    Tied F x M u v := by
  right
  refine ⟨by simp [h],by simp [h],fun f => ?_⟩
  rw [p.match_iff h d f]
  constructor
  · intro e
    refine ⟨place M f v,?_⟩
    intro z hz
    rw [h] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact e
    rw [mem_singleton.mp hz]
  rintro ⟨i,hi⟩
  exact (hi _ (by simp [h])).trans (hi _ (by simp [h])).symm

theorem Trial.one_constant (p : Trial U t F) (hc : U.card = 4) (q : Book F D)
    (r : Quad U x y u v) (h : (D x).src = {u,v})
    (a : (D u).src = ∅) (b : (D v).src = ∅) :
    u ∈ (D y).src ∧ (D y).src.card = 2 := by
  have av : Available F U y u := by
    apply r.rotate.available p.toSystem q
    · intro e
      have hv : v ∈ (D x).src := by simp [h]
      simp [e,r.yv.symm,r.uv.symm] at hv
    exact Ne.symm (by simp [b])
  have z := (q u).fixed a
  exact ⟨p.partner r.rotate (q y) av z,p.partner_size hc r.rotate (q y) av z⟩

theorem Trial.two_constants (p : Trial U t F) (hc : U.card = 4) (q : Book F D)
    (r : Quad U x y u v) (h : (D x).src = {u,v})
    (a : (D u).src = ∅) (b : (D v).src = ∅) : False := by
  obtain ⟨hu,hs⟩ := p.one_constant hc q r h a b
  have hv := (p.one_constant hc q r.swap (h.trans (pair_comm _ _)) b a).1
  have he : (D y).src = {u,v} := by
    symm
    apply eq_of_subset_of_card_le _ (by simp [hs,r.uv])
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨hu,hv⟩
  have av := r.available p.toSystem q (Ne.symm (by simp [a])) (Ne.symm (by simp [b]))
  exact p.conflict r.mx r.my r.xy av ((q x).tied_pair h r.uv) ((q y).tied_pair he r.uv)
    r.yu.symm r.yv.symm r.xu.symm r.xv.symm r.uv

end FracDenom.Merger
