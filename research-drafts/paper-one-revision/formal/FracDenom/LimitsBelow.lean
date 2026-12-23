/-
Missed rates admit strict improvements. At a rate above two, only the first tight price has to change.
-/
import FracDenom.LimitsFinite
import FracDenom.SpliceTight

open Finset SimpleGraph
namespace FracDenom.Limits

open Swing
variable {f g u v : ℕ → ℕ} {s t q a b p L : ℕ}
open Rings


open Interpolation

def Wide (u : ℕ → ℕ) : Prop :=
  ∃ b > 0, ∀ s, (2*b+1)*s ≤ b*u s

theorem of_price (hf : Price f) (h : f ≤ u) (hp : 3 ≤ f 1) : Wide u := by
  obtain ⟨k,hk⟩ := Low.exists_scale hf hp
  exact ⟨k,hk.pos,fun t => (hk.slope t).trans (Nat.mul_le_mul_left _ (h t))⟩

theorem room (h : Wide u) (ht : 0 < t) : 2*t < u t := by
  obtain ⟨b,hb,e⟩ := h
  have w := e t
  rw [add_mul,one_mul,mul_comm 2 b,mul_assoc] at w
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Nat.lt_add_of_pos_right ht) w)

theorem cheap (hf : Price f) (hu : f ≤ u) (h : ¬Wide u) :
    f ≤ fun s => 2*s := by
  have e : f 1 ≤ 2 := Nat.le_of_not_gt fun k => h (of_price hf hu k)
  intro s
  calc
    _ = f (s*1) := by rw [mul_one]
    _ ≤ s * f 1 := (series hf).mult_le ..
    _ ≤ s * 2 := Nat.mul_le_mul_left _ e
    _ = 2*s := mul_comm ..

theorem two (e : ∀ t, 2*t ≤ u t) (h : ¬Wide u) :
    Greatest u (fun t => 2*t) :=
  ⟨Price.linear _,e,fun _ hf hu => cheap hf hu h⟩

theorem at_best (w : Mixed.Base f a b) (ht : 0 < t) (he : t ∈ w.tight) :
    Best f t := by
  refine ⟨ht,fun s => Nat.le_of_mul_le_mul_left ?_ w.den⟩
  rw [← mul_assoc,← w.on.mp he,mul_right_comm,mul_comm _ t,mul_left_comm b t]
  exact Nat.mul_le_mul_left _ (w.floor s)

theorem slack (w : Mixed.Base f a b) (h : ¬∃ q, Best u q) (hu : f ≤ u)
    (ht : 0 < t) (he : t ∈ w.tight) : f t < u t := by
  refine (hu t).lt_of_ne fun e => h ⟨t,ht,fun s => ?_⟩
  rw [← e]
  exact ((at_best w ht he).2 s).trans (Nat.mul_le_mul_left _ (hu s))

theorem raise (hf : Price f) (hp : 3 ≤ f 1) (h : ¬∃ q, Best u q) (hu : f ≤ u) :
    ∃ t, Best f t ∧ Splice.Covers f (bump f t) ∧ bump f t ≤ u := by
  classical
  obtain ⟨a,b,hb⟩ := Splice.base hf hp
  let d := Nat.find hb.touch
  obtain ⟨hd,he⟩ : 0 < d ∧ d ∈ hb.tight := Nat.find_spec hb.touch
  have ha : Atoms.Atom hb.tight d := by
    refine ⟨he,fun s hs t _ hst => ?_⟩
    rcases eq_zero_or_pos s with h'|h'
    · exact Or.inl h'
    have : d ≤ s := Nat.find_min' hb.touch ⟨h',hs⟩
    omega
  refine ⟨d,at_best hb hd he,Splice.bump_cover hf (Mixed.delete hb hd ha),fun s => ?_⟩
  rcases eq_or_ne s d with rfl|e
  · simpa [bump] using (show f d + 1 ≤ u d from slack hb h hu hd he)
  simpa [bump,e] using hu s

theorem improve (h : ¬∃ q, Best u q) (e : Wide u) (hf : Price f) (hu : f ≤ u) :
    ∃ g, Price g ∧ f < g ∧ g ≤ u := by
  by_cases hp : 3 ≤ f 1
  · obtain ⟨t,_,c,hg⟩ := raise hf hp h hu
    exact ⟨_,c.high,c.strict,hg⟩
  obtain ⟨b,hb,w⟩ := e
  have hr := Price.round hb (Nat.lt_succ_self (2*b))
  refine ⟨_,hf.maximum hr,⟨fun _ => le_max_left ..,fun z => ?_⟩,
    fun s => max_le (hu s) ((rounded hb).mpr (w s))⟩
  have hw : (2*b+1)*1 ≤ b*f 1 := (rounded hb).mp ((le_max_right ..).trans (z 1))
  have hm := Nat.mul_le_mul_left b (show f 1 ≤ 2 by omega)
  rw [mul_comm b 2] at hm
  omega

theorem greatest_iff : (∃ f, Greatest u f) ↔ ¬Wide u ∨ ∃ q, Best u q := by
  constructor
  · rintro ⟨f,hf,hu,w⟩
    by_contra! hn
    obtain ⟨g,hg,e,v⟩ := improve (by simpa using hn.2) hn.1 hf hu
    exact e.not_ge (w g hg v)
  rintro (h|h)
  · by_cases he : ∀ t, 2*t ≤ u t
    · exact ⟨_,two he h⟩
    push Not at he
    exact greatest (forces_iff.mpr (Or.inl he))
  exact greatest (forces_iff.mpr (Or.inr h))

theorem maximal_iff :
    (∃ f, Price f ∧ f ≤ u ∧ ∀ g, Price g → g ≤ u → ¬ f < g) ↔ ∃ f, Greatest u f := by
  constructor
  · rintro ⟨f,hf,hu,w⟩
    exact ⟨f,hf,hu,fun g hg hv s => by
      have e := w _ (hf.maximum hg) (fun t => max_le (hu _) (hv _))
      have v : f ≤ fun t => max (f t) (g t) := fun _ => le_max_left ..
      exact (le_max_right ..).trans ((v.eq_or_lt.resolve_right e).symm.le s)⟩
  exact fun ⟨f,hf,hu,w⟩ => ⟨f,hf,hu,fun g hg h e => e.not_ge (w g hg h)⟩

end FracDenom.Limits
