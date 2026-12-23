/-
Each new consecutive translate adds at least one value unless the circle has been filled.
-/
import FracDenom.OrbitRotate

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}
variable {S T U : Finset (Color p)}


def Ban (S T : Finset (Color p)) := ∀ x ∈ S, ∀ y ∈ T, ¬ Near x y

theorem Ban.symm (v : Ban S T) : Ban T S := fun _ hx _ hy e => v _ hy _ hx e.symm

theorem escape (hx : x ∈ S) (hy : y ∉ S) : ∃ j ∈ S, j+1 ∉ S := by
  by_contra! h
  have hv (n : ℕ) : x+n ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact h _ ih
  exact hy (by simpa using hv (y-x).val)

def Reach (S U : Finset (Color p)) (d : ℕ) :=
  ∀ j ∈ U, ∃ x ∈ S, ∃ a : ℕ, p.m ≤ a ∧ a ≤ p.m+d ∧ x+a = j

theorem Ban.cut (v : Ban S T) (a : Reach S U d) (h : 2*p.m+d ≤ p.n) :
    U ⊆ Tᶜ := by
  intro y hy
  obtain ⟨x,hx,j,hl,hu,rfl⟩ := a y hy
  exact mem_compl.mpr fun ht => v x hx _ ht (Rings.jump p.right x hl (by omega))

theorem Ban.grow (v : Ban S T) (hs : S.Nonempty) (ht : T.Nonempty) (h : 2*p.m+d ≤ p.n) :
    ∃ U, Reach S U d ∧ U.card = S.card+d := by
  induction d with
  | zero =>
    refine ⟨S.map (Equiv.addRight (p.m:Color p)).toEmbedding,?_,by simp⟩
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
    exact ⟨x,hx,p.m,le_rfl,le_rfl,rfl⟩
  | succ d ih =>
    obtain ⟨U,hu,hc⟩ := ih (by omega)
    obtain ⟨y,hy⟩ := ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [hc]; have := card_pos.mpr hs; omega)
    obtain ⟨j,hj,hn⟩ := escape hx (fun hy' =>
      mem_compl.mp (v.cut hu (by omega) hy') hy)
    refine ⟨insert (j+1) U,?_,by rw [card_insert_of_notMem hn,hc,add_assoc]⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · obtain ⟨k,hk,a,h₁,h₂,rfl⟩ := hu j hj
      exact ⟨k,hk,a+1,by omega,by omega,by rw [Nat.cast_succ,add_assoc]⟩
    obtain ⟨k,hk,a,h₁,h₂,he⟩ := hu i hi
    exact ⟨k,hk,a,h₁,by omega,he⟩

theorem Ban.bound (v : Ban S T) (hs : S.Nonempty) (ht : T.Nonempty) :
    S.card + T.card ≤ 2*p.m := by
  have := p.right.room
  obtain ⟨U,hu,hc⟩ := v.grow hs ht (d := p.n-2*p.m) (by omega)
  have hv := card_le_card (v.cut hu (by omega))
  rw [card_compl,show Fintype.card (Color p) = p.n from ZMod.card _] at hv
  have hn := card_le_univ T
  rw [show Fintype.card (Color p) = p.n from ZMod.card _] at hn
  omega

end FracDenom.Orbit
