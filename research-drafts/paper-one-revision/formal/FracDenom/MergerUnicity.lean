/-
Once the other marks are placed, at most one row can complete a loss.
-/
import FracDenom.MergerRelabel

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


omit [Fintype X] [Fintype I] [Fintype Ω] in
theorem occ_erase (h : y ∈ M.src) (f : Frame X I) (i : I) :
    occurrences M f i = ((M.src.erase y).filter fun z => place M f z = i).card +
      if place M f y = i then 1 else 0 := by
  have hn : y ∉ (M.src.erase y).filter fun z => place M f z = i := by simp
  unfold occurrences
  conv => lhs; rw [← insert_erase h,filter_insert]
  split
  · rw [card_insert_of_notMem hn]
  simp

theorem Profile.unique (p : Profile F x M)
    (hy : y ∈ M.src) (h : ∀ z ∈ M.src, z ≠ y → place M f z = place M g z)
    (a : Loss F x f) (b : Loss F x g) : place M f y = place M g y := by
  rcases p.cases with ⟨he,_⟩|⟨hc,_,u|u⟩
  · simp [he] at hy
  · have hn : (M.src.erase y).Nonempty := by
      rw [← card_pos,card_erase_of_mem hy]
      omega
    obtain ⟨z,hz⟩ := hn
    obtain ⟨n,hz⟩ := mem_erase.mp hz
    obtain ⟨i,hi⟩ := (u f).mp a
    obtain ⟨j,hj⟩ := (u g).mp b
    exact (hi _ hy).trans ((hi _ hz).symm.trans
      ((h _ hz n).trans ((hj _ hz).trans (hj _ hy).symm)))
  by_contra he
  let r := place M f y
  have hf := (u.2 f).mp a r
  have hg := (u.2 g).mp b r
  have eq : ((M.src.erase y).filter fun z => place M f z = r) =
      ((M.src.erase y).filter fun z => place M g z = r) := by
    apply filter_congr
    intro z hz
    rw [h _ (mem_erase.mp hz).2 (mem_erase.mp hz).1]
  rw [occ_erase hy,ite_eq_left (show place M f y = r from rfl),eq] at hf
  rw [occ_erase hy,ite_eq_right (show place M g y ≠ r from Ne.symm he)] at hg
  omega

end FracDenom.Merger
