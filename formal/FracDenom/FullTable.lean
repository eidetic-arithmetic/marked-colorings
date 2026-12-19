/-
All binary words on the marks, including the zero word. Integral and
real coordinates use the same test on a color class.
-/
import FracDenom.ProductFilter
import FracDenom.Gordan

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

abbrev Word (M : Type) := M → Bool
abbrev Record (M : Type) := ℕ × (Word M → ℕ)
abbrev Family (J M : Type) := Finset J → AddSubmonoid (Record M)

variable {J M V W Ω R : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {p k s t n : ℕ}

structure Valid (p k : ℕ) (z : Record M) : Prop where
  total : ∑ b, z.2 b = p*z.1
  count : ∀ x, ∑ b ∈ univ.filter (fun b : Word M => b x), z.2 b = k*z.1

theorem Valid.zero {z : Record M} (h : Valid p k z) (hz : z.1 = 0) : z = 0 := by
  have e := h.total
  rw [hz,mul_zero,sum_eq_zero_iff_of_nonneg (fun b _ => Nat.zero_le (z.2 b))] at e
  exact Prod.ext hz (funext fun b => e b (mem_univ b))

structure Regular (p k : ℕ) (D : Family J M) : Prop where
  decreasing : Antitone D
  admissible : ∀ T, ∀ z ∈ D T, Valid p k z
  finite : ∀ T, (D T).FG

def observe [CommSemiring R] (a : M → V) (w : Finset V → R) (b : Word M) :=
  ∑ A ∈ univ.filter (fun A => bits a A = b), w A

omit [DecidableEq M] in
theorem observed [CommSemiring R] (a : M → V) (w : Finset V → R) (b : Word M) :
    observe a w b = ∑ A, w A * (if bits a A = b then 1 else 0) := by
  simp [observe,mul_ite,sum_filter]

omit [DecidableEq M] in
theorem event (a : M → V) {G : SimpleGraph V} (f : FracColoring G) (b : Word M) :
    observe a f.w b = fullLaw f a (fun z => if z = b then 1 else 0) := observed ..

theorem valid_fold [Fintype Ω] [DecidableEq Ω] (a : M → V) {G : SimpleGraph V}
    (f : Fold G Ω (k*t)) (hn : Fintype.card Ω = p*t) : Valid p k (t,observe a f.mult) := by
  constructor
  · change ∑ b, ∑ A ∈ univ.filter (fun A => bits a A = b), f.mult A = p*t
    rw [sum_fiberwise]
    simpa [hn] using f.sum_mult (fun _ => True)
  · intro x
    have he (b : Word M) : (if b x then observe a f.mult b else 0) =
        ∑ A ∈ univ.filter (fun A => bits a A = b),
          (if a x ∈ A then f.mult A else 0) := by
      rw [observe,Finset.ite_sum_zero]
      refine sum_congr rfl fun A hA => ?_
      rw [← (mem_filter.mp hA).2]
      simp [bits]
    change ∑ b ∈ univ.filter (fun b : Word M => b x), observe a f.mult b = k*t
    rw [sum_filter]
    simp_rw [he]
    rw [sum_fiberwise,← sum_filter,f.sum_mult (fun A => a x ∈ A)]
    simp [f.size]

def Seen (G : SimpleGraph V) (a : M → V) (s n : ℕ) (z : Word M → ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold G Ω s),
    Fintype.card Ω = n ∧ observe a f.mult = z

def AtWeight (G : SimpleGraph V) (a : M → V) (q : ℝ) (z : Word M → ℝ) :=
  ∃ f : FracColoring G, f.weight = q ∧ observe a f.w = z

omit [DecidableEq M] in
theorem same [Fintype Ω] [DecidableEq Ω] {a : M → V} {b : M → W}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : Fold G Ω s} {r : Fold H Ω s}
    (he : ∀ i, f.colors (a i) = r.colors (b i)) :
    observe a f.mult = observe b r.mult := by
  funext z
  have hm (o) : bits a (f.cls o) = bits b (r.cls o) := by
    funext i; simp [bits,he]
  unfold observe
  rw [f.sum_mult,r.sum_mult]
  simp_rw [hm]

omit [DecidableEq M] in
theorem Seen.lift {a : M → V} {b : M → W} {G : SimpleGraph V} {H : SimpleGraph W}
    {z : Word M → ℕ} (e : Seen G a s n z)
    (h : ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω], Fintype.card Ω = n → LiftAt G a H b Ω s) :
    Seen H b s n z := by
  obtain ⟨Ω,i,j,f,hf,rfl⟩ := e
  obtain ⟨r,hr⟩ := h Ω hf f
  exact ⟨_,i,j,r,hf,(same hr).symm⟩

end FracDenom.Tables
