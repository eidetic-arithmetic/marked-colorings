/-
Read any subset of the tips, with all membership patterns retained.
-/
import FracDenom.FullTable
import FracDenom.DistantControl

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings Distant

variable {V U W M : Type} [Fintype M] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {p k g d L t : ℕ} {G : SimpleGraph V} {H : SimpleGraph U} {a : M → V}

theorem law_restrict {f : FracColoring G} {u : FracColoring H} {r : V → U}
    (he : fullLaw f id = fullLaw u r) (a : M → V) :
    observe a f.w = observe (r ∘ a) u.w := by
  funext b
  have h := congrFun he (fun x => if x ∘ a = b then 1 else 0)
  rw [event,event]
  exact h

variable (B : Mount V W U p k g d)

theorem read_seen (z : Word M → ℕ) :
    Seen (B.net G) (B.tip ∘ a) (k*t) (p*t) z ↔ Seen G a (k*t) (p*t) z := by
  constructor
  · intro e
    apply e.lift
    intro Ω i j hn f
    obtain ⟨q,hq⟩ := B.back G hn f
    exact ⟨q,fun x => hq (a x)⟩
  · intro e
    apply e.lift
    intro Ω i j hn f
    obtain ⟨q,hq⟩ := (B.same G hn).1 f
    exact ⟨q,fun x => hq (a x)⟩

theorem read_weight (hk : 0 < k)
    (ht : ∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∀ v, f.TightAt v) (z : Word M → ℝ) :
    AtWeight (B.net G) (B.tip ∘ a) ((p:ℝ)/k) z ↔ AtWeight G a ((p:ℝ)/k) z := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨u,hu,_,he⟩ := (B.law G hk _).mp ⟨f,hf,rfl⟩
    exact ⟨u,hu,law_restrict he a⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,he⟩ := (B.law G hk _).mpr ⟨u,hu,ht u hu,rfl⟩
    exact ⟨f,hf,(law_restrict he.symm a).symm⟩

def Free (G : SimpleGraph V) (a : M → V) (p k L : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, 0 < s → s ≤ k*L →
    p*s < k*Fintype.card Ω →
    ∀ X : M → Finset Ω, (∀ i, (X i).card = s) →
    ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i

omit [Fintype M] [Fintype V] [DecidableEq V] in
theorem free (h : Ratio p k) (he : FreeTips B L) (hi : Function.Injective a) :
    Free (B.net G) (B.tip ∘ a) p k L := by
  classical
  intro Ω i j s hs hl hn X hx
  have ht := (Distant.extra_iff h).mpr hn
  have hv := (double_le h s).trans (((cost_bounds p k 1 s).1.trans
    (cost_bounds p k 1 s).2).trans ht)
  obtain ⟨A,_,ha,_,_⟩ := two_sets hv
  let Y := Function.extend a X (fun _ => A)
  have hy (i) : Y (a i) = X i := hi.extend_apply _ _ _
  have hz (v : V) : (Y v).card = s := by
    by_cases e : ∃ i, a i = v
    · obtain ⟨i,rfl⟩ := e
      rw [hy,hx]
    simp [Y,e,ha]
  obtain ⟨f,hf⟩ := he G hs hl ht Y hz
  exact ⟨f,fun i => (hf _).trans (hy i)⟩

end FracDenom.Tables
