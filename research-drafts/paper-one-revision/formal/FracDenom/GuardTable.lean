/-
Retain the exact tight table of any one output and release every
pair of marked lists with one spare name through the cutoff.
-/
import FracDenom.GuardFree
import FracDenom.BranchRepair
import FracDenom.PairSets

open Finset SimpleGraph
namespace FracDenom.Guard
open Branch

abbrev Table := ℕ → ℕ → Prop
def entry {W : Type} (R : Rule W) (w : W) : Table := fun s z =>
  ∃ σ, R s σ ∧ (univ.filter fun i => σ i w = true).card = z

structure Runs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x y : V) (F : Table) (Q d g : ℕ) : Prop where
  distinct : x ≠ y
  missing : ¬ G.Adj x y
  connected : G.Connected
  degree : DegLE (G ⊔ edge x y) d
  wide : g ≤ (G ⊔ edge x y).egirth
  lower : 3 ≤ fracChromaticNumber G
  tight : ∀ s z, pairCount G x y s (3*s) z ↔ F s z
  spare : ∀ s, 0 < s → s ≤ Q → ∀ z, z ≤ s → pairCount G x y s (3*s+1) z

variable {W X V : Type} [Fintype V] [DecidableEq V] {s Q M d g t : ℕ}
    {K : Book W} {L : Book X} {b : X} {P : Panel (Wire W X) V}

theorem Rare.on_graph (r : Rare L b Q M) (h : P.Realizes (System K L b M) d g) (w : W) :
    Runs (P.graph {aux 2}) (P.left (target w)) (P.right (target w))
      (entry (fun _ => K.Good) w) Q d g := by
  have hne : (target w : Wire W X) ≠ aux 2 := by simp [target,aux]
  refine ⟨h.apart _,fun e => hne (Set.mem_singleton_iff.mp ((h.marked _ _).mp e)),
    h.connected _,?_,?_,h.lower _,?_,?_⟩
  · rw [← h.toggle]; exact h.degree _
  · rw [← h.toggle]; exact h.wide _
  · intro s z
    constructor
    · rintro ⟨Ω,i,j,f,hn,hf⟩
      obtain ⟨σ,hσ,hz,he⟩ := h.sound hn f
      exact ⟨main σ,r.read hσ hz,(he.read (target w)).symm.trans (hf ())⟩
    · rintro ⟨τ,hτ,rfl⟩
      obtain ⟨σ,hσ,hz,rfl⟩ := steady L b M hτ
      obtain ⟨f,hf⟩ := h.complete σ hσ hz
      exact ⟨_,inferInstance,inferInstance,f,by simp [mul_comm],fun _ => hf.read (target w)⟩
  · intro s hs hu z hz
    let τ : Fin s → W → Bool := fun i _ => decide (i.val < z)
    obtain ⟨σ,hσ,hz',he⟩ := r.free (K := K) τ hs hu
    have hh : (univ.filter fun i => σ i (aux 2) = true).card = 1 :=
      by rw [← hz']; unfold tally spare; congr 2
    have hc : (univ.filter fun i => σ i (target w) = true).card = z := by
      change (univ.filter fun i => main σ i w = true).card = z
      rw [he]
      simpa [τ,min_eq_right hz] using prefix_count s z
    have hf := h.spare (aux 2) (target w) hne σ hσ hh
    rw [hc] at hf
    exact hf

def fee (d g w x M t u : ℕ) := price (d+2) g (2*(w+x+3)+3) (work M t u)

theorem Rare.realize [Fintype W] [Fintype X] {R : Rule W} (r : Rare L b Q M) (hl : L.Small d)
    (h : Compiles d t R) (w : W) (g : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (x y : U),
      Fintype.card U ≤ fee d g (Fintype.card W) (Fintype.card X) M t L.cost ∧
      Runs G x y (entry R w) Q (cap (d+2)) g := by
  obtain ⟨K,hk,hc,he⟩ := h
  have h' := (build hk hl b M).weaken le_rfl (show _ ≤ work M t L.cost by unfold work; omega)
  obtain ⟨U,i,j,P,hu,hp⟩ := h'.precise g
  have eq : (fun _ => K.Good) = R := funext fun s => funext fun σ => propext (he s σ)
  rw [← eq]
  refine ⟨U,i,j,_,_,_,?_,r.on_graph hp w⟩
  simpa only [Wire,Fintype.card_sum,Fintype.card_fin,← add_assoc,fee] using hu

end FracDenom.Guard
