/-
Representative graph at a fixed target. A large one-fold palette treats the empty list.
-/
import FracDenom.IntegerLineProduct

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}

theorem cutoff (hc : 3 ≤ c) (t : ℕ) : 2*t ≤ c*t+1 :=
  (Nat.mul_le_mul_right t (show 2 ≤ c by omega)).trans (Nat.le_succ _)

theorem pad_list (h : Bounds c H) (t : ℕ) :
    ∃ J, J.Nonempty ∧ Bounds c J ∧ H ⊆ J ∧
      (∀ x ∈ J, x ∉ H → c*x.1 < x.2 ∧ c*t+1+2*x.1 < x.2+2*t) ∧
      (H.Nonempty → H = J) := by
  by_cases e : H.Nonempty
  · exact ⟨H,e,h,Subset.rfl,fun _ hx hn => (hn hx).elim,fun _ => rfl⟩
  rw [not_nonempty_iff_eq_empty.mp e] at *
  refine ⟨{(1,c*t+c+4)},singleton_nonempty _,⟨h.high,?_,?_⟩,empty_subset _,?_,fun he => (e he).elim⟩
  · simp
  · simp
    omega
  · simp
    omega

theorem sample (h : Bounds c H) (ht : 0 < t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ Median.Frame c G ∧ (∀ x ∈ H, HasFold G x.1 x.2) ∧
      (HasFold G t (c*t+1) → Entails H t (c*t+1)) ∧
      (∀ u, HasFold G u (c*u) → u ∈ sums c H) ∧
      ((∀ x ∈ H, c*t+1+2*x.1 < x.2+2*t) → ¬ HasFold G t (c*t+1)) := by
  obtain ⟨J,hj,hb,he,hl,hr⟩ := pad_list h t
  let : Nonempty J := ⟨⟨_,hj.choose_spec⟩⟩
  have hu (ha : ∀ x ∈ H, c*t+1+2*x.1 < x.2+2*t) :
      ¬ HasFold (graph (layer hb)) t (c*t+1) := by
    apply Flags.exclude _ ht (cutoff h.high t)
    intro i
    by_cases e : i.val ∈ H
    · exact ha _ e
    exact (hl _ i.property e).2
  refine ⟨_,inferInstance,graph (layer hb),connected hb.ratio _,frame hb,
    fun x hx => listed hb x (he hx),?_,?_,hu⟩
  · intro hf
    have hn : H.Nonempty := by
      by_contra e
      exact hu (fun x hx => (e ⟨x,hx⟩).elim) hf
    rw [hr hn]
    exact (test hb).mp hf
  intro u hf
  refine sums_le (c := c) (H := J) (sums c H) ?_ ((exact_iff hb).mp hf)
  intro s hs
  apply AddSubmonoid.subset_closure
  change (s,c*s) ∈ H
  by_contra hg
  exact (Nat.lt_irrefl _) (hl _ hs hg).1

end FracDenom.IntegerLine
