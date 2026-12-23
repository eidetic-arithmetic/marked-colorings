/-
If a tight descent prevents an increase, the immediate successor has strict splitting.
-/
import FracDenom.HigherTests

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

theorem strict_next (hr : Rise f) (h1 : 3 ≤ f 1) (z : Strict f t)
    (e : f (t+1) = f t+2) : Strict f (t+1) := by
  refine ⟨Nat.succ_pos _,fun i j a b w => ?_⟩
  rcases i with _|i
  · omega
  rcases eq_zero_or_pos i with rfl|d
  · have : t=j := by omega
    rw [this] at e ⊢
    change f (j+1) < f 1+f j
    omega
  have := hr i
  have := z.2 i j d b (by omega)
  omega

theorem bump_le (le : f ≤ h) (g : f t < h t) : bump f t ≤ h := by
  intro s
  by_cases e : s=t
  · subst s
    simpa [bump] using g
  simpa [bump,e] using le s

theorem move (hc : 3 ≤ c) (hf : Price f) (hh : Price h) (hl : Floor c f)
    (w : f ≤ h) (a : First f h t) (hu : f t ≤ c*t+(c-2)) :
    (Price (bump f t) ∧ bump f t ≤ h) ∨
    (Price (bump f (t+1)) ∧ bump f (t+1) ≤ h ∧ f (t+1)=c*(t+1)) := by
  have l := a.strict hh
  by_cases y : f t+3 ≤ f (t+1)
  · exact .inl ⟨(Higher.increase hc hf hl hu).mpr ⟨l,y⟩,bump_le w a.1⟩
  have b := rising hc hf hl
  have := b t
  have := hl (t+1)
  have h1 : 3 ≤ f 1 := hc.trans (by simpa using hl 1)
  have z := strict_next b h1 l (by omega)
  rw [mul_add,mul_one] at *
  have x := (rising hc hh (fun s => (hl s).trans (w s))) t
  have d := a.1
  right
  refine ⟨(Levels.increase hc hf hl ?_).mpr z,bump_le w (by omega),by omega⟩
  rw [mul_add,mul_one]
  omega

theorem cover (hc : 3 ≤ c) (w : Splice.Covers f h) (hl : Floor c f)
    (a : First f h t) (hu : f t ≤ c*t+(c-2)) : h = bump f t := by
  have eq (i) (y : Price (bump f i)) (b : bump f i ≤ h) : h = bump f i :=
    let g := Splice.bump_cover w.low y
    ((w.gap _ y g.strict.le b).resolve_left g.strict.ne').symm
  rcases move hc w.low w.high hl w.strict.le a hu with ⟨y,b⟩|⟨y,b,-⟩
  · exact eq _ y b
  have z := a.1
  rw [eq _ y b] at z
  simp [bump] at z

theorem obstruction (hc : 3 ≤ c) (w : Splice.Covers f h) (hl : Floor c f)
    (hn : ∀ t, h ≠ bump f t) : ∃ t, First f h t ∧ c*t+(c-1) ≤ f t := by
  obtain ⟨t,ht⟩ := first w.strict
  exact ⟨t,ht,by_contra fun e => hn t (Higher.cover hc w hl ht (by omega))⟩

end FracDenom.Higher
