/-
A fixed count at the common multiples determines the full real
weight slice, even when the covering constraints are inequalities.
A positive fixed count detects the optimum by itself.
-/
import FracDenom.FixedTrim

open Finset SimpleGraph
namespace FracDenom.FixedTrim
open LPBasis

variable {V : Type} {G : SimpleGraph V} {a b : V} {k n x q : ℕ}

def Forced (G : SimpleGraph V) (a b : V) (n k x : ℕ) :=
  ∀ (q : ℕ), 0 < q → ∀ f : Fold G (Fin (n*q)) (k*q), f.joint a b = x*q

theorem Forced.flip (h : Forced G a b n k x) : Forced G b a n k x := by
  intro q hq f
  rw [Fold.joint,inter_comm]
  exact h q hq f

variable [Fintype V] [DecidableEq V]

theorem count_histogram {J : Fin n → Finset V} {C : V → Finset (Fin n)}
    {g : FracColoring G} (hh : ∀ I, (hist J univ I : ℝ) = k * g.w I)
    (he : ∀ i v, i ∈ C v ↔ v ∈ J i) (u v : V) :
    k * eventMass g.w {u} {v} = ((C u ∩ C v).card : ℝ) := by
  have e : univ.filter (fun o => MeetsBoth {u} {v} (J o)) = C u ∩ C v := by
    ext i; simp [he,MeetsBoth,Finset.Nonempty]
  unfold eventMass
  rw [Finset.mul_sum]
  simp only [← hh,← Nat.cast_sum,hist_filter,e]

theorem Forced.observe {u : V} {z : ℕ} (h : Forced G a b n k x) (hne : a ≠ b) (hk : 0 < k)
    (rel : ∀ (q : ℕ), 0 < q → ∀ C : V → Finset (Fin (n*q)), (∀ i, k*q ≤ (C i).card) →
      Constant (C a) (C b) (k*q) (x*q) → (C a ∩ C u).card = z*q)
    (f : FracColoring G) (hf : f.weight = (n:ℝ)/k) :
    eventMass f.w {a} {u} = (z:ℝ)/k := by
  apply f.induction_at_weight hk hf (event_mixtures _ _ _)
  intro g H _ q hq _ hc
  have hn : ((k*q:ℕ):ℝ)*g.weight = ((n*q:ℕ):ℝ) := by
    rw [H.same,hf]; push_cast; field_simp
  obtain ⟨J,C,hJ,hl,hs,_,he⟩ := cleared_list hc hn
  have hh := count_histogram hJ he a u
  rw [rel q hq C hl (all_choices C hl hs hne (h q hq))] at hh
  push_cast at hh
  apply (eq_div_iff (by positivity : (k : ℝ) ≠ 0)).mpr
  apply mul_right_cancel₀ (by positivity : (q : ℝ) ≠ 0)
  linarith only [hh]

theorem Forced.event (h : Forced G a b n k x) (hne : a ≠ b) (hk : 0 < k)
    (f : FracColoring G) (hf : f.weight = (n:ℝ)/k) :
    eventMass f.w {a} {b} = (x:ℝ)/k :=
  h.observe hne hk (fun _ hq _ hl hc => hc.full (hl _) (hl _) (Nat.mul_pos hk hq)) f hf

theorem Forced.tight (h : Forced G a b n k x) (hne : a ≠ b) (hk : 0 < k) (hx : 0 < x)
    (f : FracColoring G) (hf : f.weight = (n:ℝ)/k) : f.TightAt a := by
  have hh := h.observe (u := a) (z := k) hne hk
    (fun _ hq _ hl hc => by rw [inter_self]; exact hc.tight (hl _) (hl _) (Nat.mul_pos hx hq)) f hf
  rw [div_self (by positivity)] at hh
  simpa [FracColoring.TightAt,eventMass,sum_filter,MeetsBoth,Finset.Nonempty] using hh

theorem tight_floor {r : ℝ}
    (ht : ∀ f : FracColoring G, f.weight = r → f.TightAt a) :
    r ≤ fracChromaticNumber G := by
  obtain ⟨f,hf⟩ := exists_optimal G
  by_contra! h
  have hp : 0 < r-f.weight := by linarith
  let c (I : Finset V) := if I = {a} then r-f.weight else 0
  let g : FracColoring G :=
    { w := fun I => f.w I + c I
      nonneg := fun I => add_nonneg (f.nonneg I) (by unfold c; split <;> linarith)
      indep := fun I hi => by
        rw [f.indep I hi,zero_add]
        have hI : I ≠ {a} := fun he => hi (by rw [he]; simp [SimpleGraph.IsIndepSet])
        simp [c,hI]
      cover := fun v => (f.cover v).trans (sum_le_sum fun I _ => le_add_of_nonneg_right
        (by unfold c; split <;> linarith)) }
  have hw : g.weight = r := by
    change ∑ I, (f.w I + c I) = _
    rw [sum_add_distrib,show ∑ I, f.w I = f.weight from rfl]
    simp [c]
  have hh := ht g hw
  change ∑ I ∈ univ.filter (fun I : Finset V => a ∈ I), (f.w I + c I) = 1 at hh
  rw [sum_add_distrib] at hh
  have ht' : ∑ I ∈ univ.filter (fun I : Finset V => a ∈ I), c I = r-f.weight := by simp [c]
  linarith [f.cover a]

theorem Forced.price (h : Forced G a b n k x) (hne : a ≠ b) (hk : 0 < k) (hx : 0 < x)
    (he : HasFold G k n) : fracChromaticNumber G = (n:ℝ)/k :=
  le_antisymm (he.ratio hk) (tight_floor (h.tight hne hk hx))

end FracDenom.FixedTrim
