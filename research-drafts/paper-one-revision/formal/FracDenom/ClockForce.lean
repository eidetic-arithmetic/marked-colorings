/-
A one-backtrack frame forces every window containing the chosen letter. Two backtracks exclude winding altogether.
-/
import FracDenom.ClockBack

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
variable {u b : Site m}
variable {R : Site h → Finset (Site m)} {r : ℕ}
open Rings (arc mem_arc arc_card self_mem)
variable {x y : Site m}

def windows (x : Site m) := univ.filter fun y => x ∈ arc m y

theorem window : y ∈ windows x ↔ x ∈ arc m y := by simp [windows]

theorem windows_bound (hm : 0 < m) (x : Site m) : (windows x).card ≤ m := by
  apply Clear.bound _ hm
  intro y hy hz
  exact disjoint_left.mp ((adjacent hm).mpr (Or.inl rfl)) (window.mp hy) (window.mp hz)

def Limited (R : Site h → Finset (Site m)) (x : Site m) :=
  ∀ i y, y ∈ R i → x ∈ arc m y

theorem back_count (e : h = m+d) (a : Rows R) (f : Limited R x) (k : Site h) :
    let L := fun i => back x d (i+k)
    h ≤ ((hits R L).image L).card+1 ∧ ((hits R L).image L) ⊆ windows x := by
  let L := fun i => back x d (i+k)
  have ht : Maps L := by
    intro i
    unfold L
    rw [add_right_comm]
    exact back_maps e x _
  have hv (i : Site h) (hi : i ∈ hits R L) : x ∈ arc m (L i) := f _ _ (sees.mp hi)
  have hu : Set.InjOn L (hits R L) := by
    intro i hi j hj he
    exact add_right_cancel (back_inj e (hv _ hi) (hv _ hj) he)
  refine ⟨?_,?_⟩
  · exact (card_image_of_injOn hu).symm ▸ a.2 L ht
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact window.mpr (hv _ hi)

theorem Rows.force (e : h = m+1) (hm : 0 < m) (a : Rows R) (f : Limited R x) :
    ∀ i y, y ∈ R i ↔ x ∈ arc m y := by
  have hc (k : Site h) :
      let L := fun i => back x 1 (i+k)
      (hits R L).image L = windows x := by
    obtain ⟨hv,hu⟩ := back_count e a f k
    exact eq_of_subset_of_card_le hu ((windows_bound hm x).trans (by omega))
  intro i y
  refine ⟨f i y,fun hy => ?_⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp ((hc 0).symm ▸ window.mpr hy :
    y ∈ (hits R (fun i => back x 1 (i+(0:Site h)))).image (fun i => back x 1 (i+0)))
  let k := j-i
  have he : back x 1 (i+k) = y := by simpa [k] using hj
  have hl : y ∈ windows x := window.mpr hy
  have hh := hc k
  dsimp only at hh
  rw [← hh] at hl
  obtain ⟨l,hu,ht⟩ := mem_image.mp hl
  have hv : back x 1 (l+k) = y := ht
  have hw := back_inj e (hv.symm ▸ hy) (he.symm ▸ hy) (hv.trans he.symm)
  have hd : l = i := add_right_cancel hw
  subst l
  exact he ▸ sees.mp hu

theorem Rows.exclude (e : h = m+2) (hm : 0 < m) (a : Rows R) (f : Limited R x) : False := by
  obtain ⟨hv,hu⟩ := back_count e a f 0
  have := (card_le_card hu).trans (windows_bound hm x)
  omega

end FracDenom.OddPal
