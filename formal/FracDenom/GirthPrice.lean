/-
Preservation of the whole price sequence whenever the source pays
at most one symbol above the fractional lower bound.
-/
import FracDenom.GirthPorts
import FracDenom.GridCost

open SimpleGraph Finset
namespace FracDenom.Girth
open Rings

variable {V W : Type} {R : SimpleGraph V} {H : SimpleGraph W} {s m n p k q u v L : ℕ}

theorem pull_fold (r : W → V) (h : ∀ ⦃a b⦄, H.Adj a b → R.Adj (r a) (r b))
    (e : HasFold R s m) : HasFold H s m := by
  obtain ⟨Ω,i,hc,⟨f⟩⟩ := e
  exact ⟨Ω,i,hc,⟨f.pull r h⟩⟩

theorem extra_le (hk : 0 < k) (p s : ℕ) :
    (extra p k s:ℝ) ≤ (p:ℝ)/k*s+1 := by
  have he : extra p k s * k ≤ p*s+k := by
    by_cases hs : k ∣ s
    · obtain ⟨t,rfl⟩ := hs
      rw [extra,rounded_mul hk,ite_eq_left (dvd_mul_right ..)]
      exact le_of_eq (by ring)
    · rw [extra,ite_eq_right hs,add_zero,roundUp]
      exact (Nat.div_mul_le_self ..).trans (Nat.add_le_add_left (Nat.sub_le ..) _)
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity),sub_mul,one_mul,
    sub_le_iff_le_add]
  exact_mod_cast he

variable [Fintype V] [DecidableEq V] {G : SimpleGraph (Point V n)}
    (h : Links R q G) (hq : 0 < q) (hn : 0 < n) (C : R.Coloring (Fin q))

include h hq hn C

theorem Links.price (ht : ∀ f : FracColoring R, f.weight = fracChromaticNumber R →
    ∀ x, f.TightAt x)
    (hs : (foldPrice R s:ℝ) ≤ fracChromaticNumber R*s + 1) :
    foldPrice G s = foldPrice R s := by
  have hup := (pull_fold Prod.fst (fun _ _ hxy => h.projects hxy) (foldPrice.has R s)).bound
  apply hup.antisymm
  by_contra! hl
  have h₁ : (foldPrice G s:ℝ) + 1 ≤ foldPrice R s := by exact_mod_cast hl
  have h₂ : (foldPrice G s:ℝ) = fracChromaticNumber R*s := by
    have := foldPrice.lower G s
    rw [h.chi hq hn C] at this
    linarith
  have hpos : 0 < s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,(foldPrice.series R).zero] at hl
    omega
  obtain ⟨Ω,i,hm,⟨f⟩⟩ := foldPrice.has G s
  classical
  obtain ⟨u,_⟩ := h.named hq hn C ht f hpos
    ((div_eq_iff (by positivity)).mpr (by rw [hm,h₂]))
  exact hl.not_ge (HasFold.bound (G := R) (s := s) ⟨Ω,i,hm,⟨u⟩⟩)

theorem Links.band (hk : 0 < k) (hv : 0 < v)
    {a b : V} (e : Band p k u v L R a b) (i j : Fin n) :
    Band p k u v L G (a,i) (b,j) := by
  have he := e.chi hk hv
  refine ⟨⟨fun s => ?_,?_⟩,?_,?_⟩
  · refine (h.price hq hn C (fun f hf => e.tight f (hf.trans he)) ?_).trans (e.price s)
    rw [he,e.price]
    exact (Nat.cast_le.mpr (cost_bounds ..).2).trans (extra_le hk p s)
  · intro Ω l d t f hm
    by_cases ht : 0 < t
    · obtain ⟨g,hg⟩ := h.named hq hn C e.tight f (Nat.mul_pos hk ht) (by
        rw [hm]; push_cast; field_simp)
      rw [Fold.joint,hg,hg]
      exact e.count g hm
    · have ht := Nat.eq_zero_of_not_pos ht
      subst t
      have h₀ := (f.joint_le (a,i) (b,j)).trans_eq (Nat.mul_zero _)
      rw [Nat.eq_zero_of_le_zero h₀]; simp
  · intro f hf x
    exact (h.mark hq hn C (fun u hu => e.tight u hu x.1) f hf).1 x.2
  · intro s hs hl z hz
    exact Occurs.pull Prod.fst (fun _ _ hxy => h.projects hxy) (a,i) (Direct.single (b,j)) (e.free s hs hl z hz)

end FracDenom.Girth
