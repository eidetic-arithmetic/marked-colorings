/- Deterministic transport of colorings along maps of supported independent sets. -/
import FracDenom.Map
import FracDenom.IntegralDefs

open Finset

namespace FracDenom
namespace ColoringTransport

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

/-- A set map need only preserve independence and coverage on the support. -/
def frac (f : FracColoring G) (F : Finset V → Finset W) (r : W → V)
    (hi : ∀ I, f.w I ≠ 0 → H.IsIndepSet (F I : Set W))
    (hm : ∀ I, f.w I ≠ 0 → ∀ x, x ∈ F I ↔ r x ∈ I) : FracColoring H where
  w := pushW F f.w
  nonneg := pushW_nonneg F f.nonneg
  indep J hJ := by
    apply pushW_eq_zero
    intro I hI
    by_contra hn
    exact hJ (hI ▸ hi I hn)
  cover x := by
    change 1 ≤ cov (pushW F f.w) x
    rw [cov_pushW]
    have h := f.cover (r x)
    change 1 ≤ cov f.w (r x) at h
    rw [cov_eq_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro I _
    by_cases hw : f.w I = 0
    · simp [hw]
    · simp only [hm I hw x]

theorem frac_weight (f : FracColoring G) (F : Finset V → Finset W) (r : W → V)
    (hi : ∀ I, f.w I ≠ 0 → H.IsIndepSet (F I : Set W))
    (hm : ∀ I, f.w I ≠ 0 → ∀ x, x ∈ F I ↔ r x ∈ I) :
    (frac f F r hi hm).weight = f.weight := by
  simpa [FracColoring.weight, frac] using sum_pushW F f.w (fun _ => 1)

theorem event_push (f : FracColoring G) (F : Finset V → Finset W)
    (A B : Finset V) (A' B' : Finset W)
    (he : ∀ I, f.w I ≠ 0 → (MeetsBoth A' B' (F I) ↔ MeetsBoth A B I)) :
    eventMass (pushW F f.w) A' B' = eventMass f.w A B := by
  classical
  unfold eventMass
  rw [Finset.sum_filter, Finset.sum_filter]
  have e := sum_pushW F f.w (fun J => if MeetsBoth A' B' J then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hw : f.w I = 0
  · simp [hw]
  · simp only [he I hw]

/-- Inverse images by a vertex map, with no injectivity requirement. -/
def preSet (r : W → V) (I : Finset V) : Finset W :=
  univ.filter fun x => r x ∈ I

omit [Fintype V] [DecidableEq W] in
@[simp] theorem mem_preSet (r : W → V) (I : Finset V) (x : W) :
    x ∈ preSet r I ↔ r x ∈ I := by simp [preSet]

omit [Fintype V] [DecidableEq W] in
theorem preSet_indep (r : W → V) (hr : ∀ {x y}, H.Adj x y → G.Adj (r x) (r y))
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    H.IsIndepSet (preSet r I : Set W) := by
  intro x hx y hy _ hxy
  exact hI ((mem_preSet r I x).1 hx) ((mem_preSet r I y).1 hy)
    (G.ne_of_adj (hr hxy)) (hr hxy)

/-- Pullback of a fractional coloring by a graph homomorphism. -/
def pullFrac (r : W → V) (hr : ∀ {x y}, H.Adj x y → G.Adj (r x) (r y))
    (f : FracColoring G) : FracColoring H :=
  frac f (preSet r) r (fun I hn => preSet_indep r hr (by
    by_contra h; exact hn (f.indep I h))) (fun I _ x => mem_preSet r I x)

theorem pullFrac_weight (r : W → V) (hr : ∀ {x y}, H.Adj x y → G.Adj (r x) (r y))
    (f : FracColoring G) : (pullFrac r hr f).weight = f.weight :=
  frac_weight _ _ _ _ _

/-- Natural-weight pushforward. -/
def pushN (F : Finset V → Finset W) (w : Finset V → ℕ) (J : Finset W) : ℕ :=
  ∑ I ∈ univ.filter (fun I => F I = J), w I

omit [DecidableEq V] in
theorem sum_pushN_filter (F : Finset V → Finset W) (w : Finset V → ℕ)
    (p : Finset W → Prop) [DecidablePred p] :
    ∑ J ∈ univ.filter p, pushN F w J = ∑ I ∈ univ.filter (fun I => p (F I)), w I := by
  classical
  unfold pushN
  simpa using (Finset.sum_fiberwise_eq_sum_filter (s := (univ : Finset (Finset V)))
    (t := univ.filter p) (g := F) (f := w))

def int {b s : ℕ} (f : IntColoring G b s) (F : Finset V → Finset W) (r : W → V)
    (hi : ∀ I, f.w I ≠ 0 → H.IsIndepSet (F I : Set W))
    (hm : ∀ I, f.w I ≠ 0 → ∀ x, x ∈ F I ↔ r x ∈ I) : IntColoring H b s where
  w := pushN F f.w
  indep J hJ := by
    by_contra hn
    apply hJ
    apply Finset.sum_eq_zero
    intro I hI
    by_contra hw
    exact hn ((Finset.mem_filter.1 hI).2 ▸ hi I hw)
  total := by
    simpa using (sum_pushN_filter F f.w (fun _ => True)).trans (by simpa using f.total)
  cover x := by
    rw [sum_pushN_filter]
    refine (f.cover (r x)).trans (le_of_eq ?_)
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    by_cases hw : f.w I = 0
    · simp [hw]
    · simp only [hm I hw x]

theorem intEvent_push (w : Finset V → ℕ) (F : Finset V → Finset W)
    (A B : Finset V) (A' B' : Finset W)
    (he : ∀ I, w I ≠ 0 → (MeetsBoth A' B' (F I) ↔ MeetsBoth A B I)) :
    intEvent (pushN F w) A' B' = intEvent w A B := by
  unfold intEvent
  rw [sum_pushN_filter, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hw : w I = 0
  · simp [hw]
  · simp only [he I hw]

def pullInt (r : W → V) (hr : ∀ {x y}, H.Adj x y → G.Adj (r x) (r y))
    {b s : ℕ} (f : IntColoring G b s) : IntColoring H b s :=
  int f (preSet r) r (fun I hn => preSet_indep r hr (f.indep I hn))
    (fun I _ x => mem_preSet r I x)

end ColoringTransport
end FracDenom
