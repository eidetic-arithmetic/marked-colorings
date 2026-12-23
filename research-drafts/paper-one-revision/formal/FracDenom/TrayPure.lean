/-
Write any single generator using one address. The graph will
realize sums by disjoint union of palettes.
-/
import FracDenom.TrayRead
import FracDenom.FoldSum

namespace FracDenom.Tray
open Branch
noncomputable section
open Classical

variable {W X I J : Type} {a b t s : ℕ} {B : I → Box J}

theorem all_on {p q : W} {e : X → W} {K : Book X}
    {σ : Fin s → W → Bool} {τ : Fin s → X → Bool}
    (h : K.Good τ) (ha : ∀ i, gate p q (σ i)) (he : ∀ i j, σ i (e j) = τ i j) :
    select p q e K s σ := by
  intro i
  unfold mask
  rw [Guard.every ha]
  have hh (P : Test X) : tally σ (keep p q e P) = tally τ P := by
    refine Guard.same_tally fun j => ?_
    have hj : σ j ∘ e = τ j := funext (he j)
    rw [keep,hj,and_iff_right (ha _)]
  simp_rw [hh]
  exact h i

theorem all_off {p q : W} (K : Book X) (e : X → W) {σ : Fin s → W → Bool}
    (h : ∀ i, ¬gate p q (σ i)) : select p q e K s σ := by
  intro i
  unfold mask
  rw [Guard.none h]
  exact Nat.zero_le _

namespace Plan

variable (P : Plan B a b t) (i : I)

abbrev Fill (s : ℕ) := ∀ j, Fin s → (P.K i j).X → Bool

def pack (τ : P.Fill i s) (k : Fin s) : Pool J a b → Bool
  | .inl (false,h) => decide (h = (P.addr i).1)
  | .inl (true,h) => decide (h = (P.addr i).2)
  | .inr (j,r) => Function.extend (P.slot i j) (τ j k) (fun _ => false) r

theorem at_address (τ : P.Fill i s) (k : Fin s) (l : I) :
    P.pass l (P.pack i τ k) ↔ l = i := by
  simp [pass,address,gate,bit,x,y,pack,← Prod.ext_iff]

theorem written (τ : P.Fill i s) (k j r) :
    P.pack i τ k (P.place i j r) = τ j k r :=
  (P.slot i j).injective.extend_apply (τ j k) (fun _ => false) r

theorem valid (τ : P.Fill i s) (h : ∀ j, (P.K i j).book.Good (τ j)) :
    P.rule s (P.pack i τ) := by
  refine ⟨⟨?_,?_,fun k => ⟨i,(P.at_address i τ k i).mpr rfl⟩⟩,?_⟩
  · intro k; simp [x,pack]
  · intro k; simp [y,pack]
  · intro l j
    by_cases he : l = i
    · subst l
      exact all_on (h j) (fun k => (P.at_address i τ k i).mpr rfl) (fun k => P.written i τ k j)
    · exact all_off _ _ fun k => mt (P.at_address i τ k l).mp he

theorem pure {z : J → ℕ} (h : (B i).Has z) :
    ∃ σ, P.rule (B i).scale σ ∧ counts out σ = z := by
  have hh (j) : (B i).column j (B i).scale (z j) :=
    ⟨1,mul_one _,by simpa only [mul_one] using h j⟩
  choose τ ht he using fun j => (P.K i j).sample.mp (hh j)
  refine ⟨P.pack i τ,P.valid i τ ht,funext fun j => Eq.trans ?_ (he j)⟩
  unfold counts
  refine Guard.same_tally fun k => ?_
  rw [bit,← P.expose i j,P.written]

end Plan
end
end FracDenom.Tray
