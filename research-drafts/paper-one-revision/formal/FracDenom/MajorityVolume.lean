/-
Any cover of this box by free names loses at least two incidences.
-/
import FracDenom.MajorityMeet
import FracDenom.MajoritySlack
import FracDenom.MajorityIncidence

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}

theorem no_volume (p : freeFamily M F) (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
    (hz : 2 ≤ Z.card) (hm : Z.card < M.card) (hl : 8 ≤ X.card + Y.card + Z.card)
    (hb : M.card*(X.card+Y.card+Z.card) ≤ X.card*(Y.card*Z.card)+M.card*2+1)
    (h : box X Y Z ⊆ M.biUnion (fun a => cells X Y Z (F a))) : False := by
  have px : X.Nonempty := card_pos.mp (by omega)
  have py : Y.Nonempty := card_pos.mp (by omega)
  have pz : Z.Nonempty := card_pos.mp (by omega)
  have : Nonempty I := ⟨px.choose⟩
  let n := X.card+Y.card+Z.card-2
  have hn : n+2 = X.card+Y.card+Z.card := by unfold n; omega
  have hs : M.card*n ≤ (box X Y Z).card+1 := by
    rw [← hn,mul_add] at hb
    rw [box,card_product,card_product]
    omega
  have hsz a (ha : a ∈ M) : (cells X Y Z (F a)).card ≤ n := by
    have := (p a ha).box_bound px py pz (by omega)
    omega
  have hk a (ha : a ∈ M) : ∃ x y z, x ∈ X ∧ y ∈ Y ∧ z ∈ Z ∧
      cells X Y Z (F a) ⊆ cone X Y Z x y z := by
    rcases (p a ha).box_cases px py pz with s|⟨x,i,y,j,z,k,e⟩
    · have := most h hsz ha hs
      omega
    exact ⟨x,y,z,i,j,k,e⟩
  choose! f g k he using hk
  let V a := cone X Y Z (f a) (g a) (k a)
  have hu : box X Y Z ⊆ M.biUnion V := by
    intro t ht
    obtain ⟨a,ha,hw⟩ := mem_biUnion.mp (h ht)
    exact mem_biUnion.mpr ⟨a,ha,(he a ha).2.2.2 hw⟩
  have hv a (ha : a ∈ M) : (V a).card ≤ n := by
    have hcn := cone_card (X := X) (a := f a) (he a ha).2.1 (he a ha).2.2.1
    unfold V
    omega
  obtain ⟨a,ha,b,hb',hab,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hm
    (f := k) (fun a h => (he a h).2.2.1)
  have hsmall := small_meet hu hv ha hb' hab hs
  unfold V at hsmall
  rw [eq] at hsmall
  have hbig := overlap (he a ha).1 (he a ha).2.1 (he b hb').2.2.1
    (he b hb').1 (he b hb').2.1 hx
  omega

end FracDenom.Majority
