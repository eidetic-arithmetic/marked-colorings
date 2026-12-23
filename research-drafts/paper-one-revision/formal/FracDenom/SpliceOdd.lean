/-
On every odd length the shift graph admits a palette of ratio
arbitrarily close to two, independently of the size of the
ground set. For any finite list of tests a single graph suffices.
-/
import FracDenom.SpliceMinimum

open SimpleGraph Finset
namespace FracDenom.Splice

variable {N k l : ℕ} {x y : Tuple (2*k) N}

def odds (k : ℕ) : Fin k ↪ Fin (2*k+1) where
  toFun i := ⟨2*i.val+1,by omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    apply Fin.ext
    dsimp only at he
    omega

noncomputable def take (x : Tuple (2*k) N) : Finset (Orders N) :=
  univ.filter fun σ => pos x σ ∈ univ.map (odds k)

theorem avoid (h : Next x y) : Disjoint (take x) (take y) := by
  rw [Finset.disjoint_left]
  intro σ hx hy
  obtain ⟨i,_,hi⟩ := mem_map.mp (mem_filter.mp hx).2
  obtain ⟨j,_,hj⟩ := mem_map.mp (mem_filter.mp hy).2
  let u : Fin (2*k) := ⟨2*i.val,by omega⟩
  let v : Fin (2*k) := ⟨2*j.val+1,by omega⟩
  have hu : u.succ = pos x σ := hi
  have hv : v.castSucc = pos y σ := hj
  have h₁ := first x σ v.succ
  have h₂ := first y σ u.castSucc
  rw [← hu,h.2,h.2] at h₁
  rw [← hv] at h₂
  have he := y.property.injective (σ.injective (h₁.antisymm h₂))
  have hh : 2*i.val = 2*j.val+1 := congrArg Fin.val he
  omega

theorem width (x : Tuple l N) : Fintype.card (Orders N) = (l+1)*block l N := by
  unfold block
  rw [count x 0,Nat.mul_div_cancel_left _ (Nat.succ_pos l)]

theorem odd_fold (x : Tuple (2*k) N) :
    ∃ d, 0 < d ∧ HasFold (shift (2*k) N) (k*d) ((2*k+1)*d) := by
  have he := width x
  have hp : 0 < block (2*k) N :=
    Nat.pos_of_mul_pos_left (he ▸ Fintype.card_pos (α := Orders N))
  refine ⟨_,hp,Orders N,inferInstance,he,⟨⟨take,?_,?_⟩⟩⟩
  · intro w
    unfold take
    rw [size,card_map,card_univ,Fintype.card_fin]
  rintro u v (hu|hu)
  · exact avoid hu
  exact (avoid hu).symm

theorem supply (m k : ℕ) : ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z),
    Expensive H m ∧ ∃ d, 0 < d ∧ HasFold H (k*d) ((2*k+1)*d) := by
  classical
  let N := tower (2*k) (m+1)+1
  have he : Expensive (shift (2*k) N) (m+1) := large (2*k) (m+1)
  obtain ⟨x,_,_,_⟩ := he Unit (by simp) fun _ => ()
  exact ⟨_,inferInstance,_,fun A i ha => he A (ha.trans (Nat.le_succ _)),odd_fold x⟩

end FracDenom.Splice
