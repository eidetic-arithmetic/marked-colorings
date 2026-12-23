/-
A synchronized pair is a single active position. Pin the second permutation relative to the first.
-/
import FracDenom.MergerParts

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}


noncomputable def joinAt (F : (X → I) → Finset Ω) (x y : X) (σ : Equiv.Perm I)
    (v : X → I) := F (fun z => if z=y then σ (v x) else v z)

noncomputable def pin (f : Frame X I) (x y : X) (σ : Equiv.Perm I) : Frame X I :=
  fun z => if z=y then (f x).trans σ else f z

noncomputable def ratio (f : Frame X I) (x y : X) := (f x).symm.trans (f y)

omit [Fintype I] in
theorem pin_ratio (f : Frame X I) (x y : X) : pin f x y (ratio f x y) = f := by
  funext z
  ext i
  by_cases h : z=y <;> simp [pin,ratio,h]

theorem System.joinAt (p : System U t F) (hx : x ∈ U) (h : x ≠ y) (σ : Equiv.Perm I) :
    System (U.erase y) t (Merger.joinAt F x y σ) := by
  have he := mem_erase.mpr ⟨h,hx⟩
  refine ⟨p.size,p.names,fun _ => p.lists _,?_,?_⟩
  · intro v w hv
    apply p.apart
    intro z hz
    by_cases hn : z=y
    · simp only [hn,↓reduceIte]
      exact σ.injective.ne (hv x he)
    simpa only [ite_eq_right hn] using hv z (mem_erase.mpr ⟨hn,hz⟩)
  intro v w hv
  apply p.same
  intro z hz
  by_cases hn : z=y
  · simp [hn,hv x he]
  simpa only [ite_eq_right hn] using hv z (mem_erase.mpr ⟨hn,hz⟩)

theorem face_pin (F : (X → I) → Finset Ω) (f : Frame X I) (x y : X) (σ : Equiv.Perm I)
    (h : y ∉ S) : face (joinAt F x y σ) f S =
      face F (pin f x y σ) (if x ∈ S then insert y S else S) := by
  unfold face
  congr 1
  funext i j
  unfold joinAt
  congr 1
  funext z
  by_cases he : z=y <;> by_cases g : x ∈ S <;> simp [mix,pin,he,h,g]

end FracDenom.Merger
