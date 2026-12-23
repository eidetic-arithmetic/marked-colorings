/-
One changed column preserves the minimum repetition count.
-/
import FracDenom.WholeFresh

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
open Majority
variable {G H : I → I → Finset Ω} {d d' : X} {a' : Ω}

theorem agreement (c : 3 ≤ Fintype.card I)
    (h : Fintype.card Ω+2 = Fintype.card I*t+Fintype.card I)
    (p : Median.Grid t G) (q : Median.Grid t H) (l : ∀ i, o ≠ i → G i = H i) :
    axis G = axis H := by
  have e {G H : I → I → Finset Ω} (p : Median.Grid t G) (q : Median.Grid t H)
      (l : ∀ i, o ≠ i → G i = H i) : axis G ≤ axis H := by
    have y {W : I → I → Finset Ω} (v : Median.Grid t W) :
        Reading t (fun i j => W j i) :=
      reading ⟨fun i j => v.size j i,fun n m => v.apart m n⟩ c h
    obtain ⟨k,u,d⟩ := (y q).attain o
    have r := (y p).bound k
    simp only [l k u] at r
    have a := (reading p c h).sum
    have b := (reading q c h).sum
    omega
  exact le_antisymm (e p q l) (e q p fun i n => (l i n).symm)

noncomputable def feed (L : Finset X → Finset Ω) (v : U → I → X) (f : Frame U I)
    (u : U) (d : X) (i : I) := L (change v f u d i)

noncomputable def line (L : Finset X → Finset Ω) (v : U → I → X) (f : Frame U I)
    (u : U) (i j : I) := cube L v (Witness.mix f {u} i j)

noncomputable def swap_in (L : Finset X → Finset Ω) (v : U → I → X) (f : Frame U I)
    (u : U) (d : X) (o i : I) :=
  if o = i then feed L v f u d else line L v f u i

theorem grid (p : Color I t κ m L) (q : Packing κ m g v) (f : Frame U I) (u : U) :
    Median.Grid t (line L v f u) := by
  have z := system p q
  refine ⟨fun _ _ => z.lists _,?_⟩
  intro i j r s h k
  apply z.apart
  intro x _
  by_cases n : x = u <;> simp [Witness.mix,n,h,k]

end FracDenom.Whole
