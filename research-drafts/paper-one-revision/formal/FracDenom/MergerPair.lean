/-
A pair rule acts on every section containing a marked position, excluding any reverse dependence.
-/
import FracDenom.MergerMatch

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Profile.reacts (p : Profile F x M) (hc : 3 ≤ Fintype.card I)
    (hy : y ∈ M.src) (a : Loss F x (turn f {y} σ)) : Varies F x y f := by
  by_cases e : Loss F x f
  · obtain ⟨τ,ht⟩ := p.rise hc hy e
    exact ⟨τ,ne_of_gt ht⟩
  exact ⟨σ,ne_of_lt (a.trans_eq (not_loss.mp e).symm)⟩

theorem Profile.pair_moves (p : Profile F x M) (hc : 3 ≤ Fintype.card I)
    (h : M.src = {u,v}) (d : u ≠ v) (f : Frame X I) : Varies F x u f := by
  apply p.reacts hc (show u ∈ M.src by simp [h])
    (σ:=Equiv.swap (place M f u) (place M f v))
  rw [p.match_iff h d]
  simp [place_turn,d.symm]

theorem Profile.excludes (p : Profile F x M) (q : Profile F u N) (s : System U t F)
    (h : M.src = {u,v}) (d : u ≠ v) : x ∉ N.src := by
  intro e
  obtain ⟨f,a⟩ := q.depends s.size e
  exact s.excludes (q.inside s e).2.symm a (p.pair_moves s.size h d f)

theorem Bad.no_pair (p : Bad U t F f) (hc : U.card = 5) (hx : x ∈ U)
    (q : Profile F x M) (h : u ≠ v) : M.src ≠ {u,v} := by
  intro he
  have e := q.pair_moves p.size he h f
  have sub : U.erase x ⊆ M.src := by
    intro z hz
    exact p.all_used hc hx q e (mem_erase.mp hz).2 (mem_erase.mp hz).1
  have := card_le_card sub
  rw [card_erase_of_mem hx,hc,he] at this
  simp [h] at this

theorem Bad.available (p : Bad U t F f) (hc : U.card = 5) (d : x ≠ y) :
    Available F U x y := by
  obtain ⟨D,q⟩ := p.book
  exact q.free p.toSystem d fun z hz => p.no_pair hc (mem_others.mp hz).2.2 (q z) d

end FracDenom.Merger
