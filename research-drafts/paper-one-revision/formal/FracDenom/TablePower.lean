/-
In a product of equal Kneser graphs, reading one name already
determines the whole coloring. All the letters of the factor
it reads must appear and exhaust the palette.
-/
import FracDenom.TableSim
import FracDenom.ProductCounts

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Rings

variable {J : Type} {s n p k d : ℕ}

theorem reduce (hs : 0 < s) (hn : 2*s < n) :
    ∃ p k d, Ratio p k ∧ s = k*d ∧ n = p*d := by
  let d := n.gcd s
  let p := n/d
  let k := s/d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n hs
  have hu : d*p = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n s)
  have hv : d*k = s := Nat.mul_div_cancel' (Nat.gcd_dvd_right n s)
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => hs.ne' (hv.symm.trans (by rw [e,mul_zero]))
  have hp : 2*k < p := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [mul_left_comm,hu,hv]
    exact hn
  exact ⟨p,k,d,⟨hk,hp,Nat.coprime_div_gcd_div_gcd hd⟩,hv.symm.trans (mul_comm ..),
    hu.symm.trans (mul_comm ..)⟩

variable [Nonempty J]

def power (J : Type) [Nonempty J] (n s : ℕ) (hs : 0 < s) : SimpleGraph (J → Palette n s) where
  Adj X Y := ∀ j, separate (X j) (Y j)
  symm := ⟨fun _ _ e j => Disjoint.symm (e j)⟩
  loopless := ⟨fun X e => by
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨x,hx⟩ := card_pos.mp (hs.trans_eq (X j).property.symm)
    exact disjoint_left.mp (e j) hx hx⟩

variable [Fintype J]

theorem projection (hs : 0 < s) (hn : 2*s < n)
    (u : Fold (power J n s hs) (Fin n) s) :
    ∃ j : J, ∃ p : Equiv.Perm (Fin n), ∀ X, u.colors X = (permute p (X j)).val := by
  classical
  obtain ⟨p,k,d,h,rfl,rfl⟩ := reduce hs hn
  let P : J → Palettes.Layer p k := fun _ => ⟨p*d,k*d,hs,by ring_nf; exact le_rfl⟩
  obtain ⟨a⟩ := Palettes.reading (P := P) h u (Fintype.card_fin _)
  let z : Fin (p*d) := ⟨0,by omega⟩
  let j := (a.atName z).1
  have hp : 0 < a.copies (a.atName z) := Fintype.card_pos_iff.mpr ⟨z,rfl⟩
  have full (c : Fin (p*d)) : ∃ b, a.atName b = ⟨j,c⟩ := by
    have he : a.copies (a.atName z) = a.copies ⟨j,c⟩ := a.uniform h (a.atName z).2 c
    obtain ⟨b,hb⟩ := Fintype.card_pos_iff.mp (hp.trans_eq he)
    exact ⟨b,hb⟩
  choose b hb using full
  have hi : Function.Injective b := by
    intro x y he
    have hh : (⟨j,x⟩ : Palettes.Name P) = ⟨j,y⟩ := (hb _).symm.trans
      ((congrArg a.atName he).trans (hb _))
    exact eq_of_heq (Sigma.mk.inj hh).2
  let e := Equiv.ofBijective b ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨j,e,fun X => ?_⟩
  ext x
  obtain ⟨c,rfl⟩ := e.surjective x
  change b c ∈ u.colors X ↔ e.toEmbedding c ∈ (X j).val.map e.toEmbedding
  rw [mem_map',a.rule,hb]
  rfl

end FracDenom.Interpolation
