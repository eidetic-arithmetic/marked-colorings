/-
One vertex of the base graph stays a singleton or is replaced by a
sparse circle. The internal graph may be installed in any ambient
graph satisfying the two stated bounds.
-/
import FracDenom.DistantCell
import FracDenom.GirthAmbient

open Finset SimpleGraph
namespace FracDenom.Canopy
open Girth Rings

variable {V : Type} {p k g D : ℕ}

structure Slot (V : Type) where
  X : Type
  fin : Fintype X
  dec : DecidableEq X
  atPort : Option V → X

attribute [instance] Slot.fin Slot.dec

structure Good (p k : ℕ) (big : Prop) (B : Slot V) (J : SimpleGraph B.X) : Prop where
  connected : J.Connected
  lower : big → (p : ℝ)/k ≤ fracChromaticNumber J
  tight : big → ∀ f : FracColoring J, f.weight = (p:ℝ)/k → ∀ x, f.TightAt x
  agree : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s = k*Fintype.card Ω →
    ∀ f : Fold J Ω s, ∀ i, f.colors (B.atPort i) = f.colors (B.atPort none)
  fill : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {s : ℕ}, p*s ≤ k*Fintype.card Ω →
    ∀ A : Finset Ω, A.card = s → ∃ f : Fold J Ω s, ∀ i, f.colors (B.atPort i) = A

def CanInstall (p k g D : ℕ) (big : Prop) (B : Slot V) : Prop :=
  ∀ {U : Type} [Fintype U] (H : SimpleGraph U) (e : B.X ↪ U), g ≤ H.egirth →
    (∀ J : SimpleGraph B.X, DegLE J (limit p) → DegLE (H ⊔ J.map e) D) →
    ∃ J : SimpleGraph B.X, Good p k big B J ∧ DegLE J (limit p) ∧ g ≤ (H ⊔ J.map e).egirth

def single (V : Type) : Slot V := ⟨Unit,inferInstance,inferInstance,fun _ => ()⟩

theorem small (p k g D : ℕ) (V : Type) : CanInstall p k g D False (single V) := by
  intro U _ H e h _
  refine ⟨⊥,⟨?_,False.elim,False.elim,?_,?_⟩,?_,h.trans (egirth_anti (sup_le le_rfl ?_))⟩
  · change (⊥ : SimpleGraph Unit).Connected
    exact ⟨fun x y => by cases x; cases y; exact .rfl⟩
  · intros; rfl
  · intro Ω _ _ s _ A ha
    exact ⟨⟨fun _ => A,fun _ => ha,fun _ _ h => False.elim h⟩,fun _ => rfl⟩
  · intro x
    rw [← card_nbr]
    exact (card_eq_zero.mpr (eq_empty_of_forall_notMem (fun _ hi =>
      False.elim (mem_nbr.mp hi)))).le.trans (Nat.zero_le _)
  · intro a b hab
    obtain ⟨x,y,hxy,-,-⟩ := (map_adj ..).mp hab
    exact False.elim hxy

theorem ports (S : Finset V) {n : ℕ} (hn : 0 < n) (h : S.card ≤ n) :
    ∃ f : Option V → Fin n, ∀ x ∈ S, ∀ y ∈ S, f (some x) = f (some y) → x = y := by
  classical
  let e := Fintype.equivFin S
  have hc : Fintype.card S ≤ n := by simpa using h
  let u : Fin n := ⟨0,hn⟩
  let f (x : V) := if hx : x ∈ S then (e ⟨x,hx⟩).castLE hc else u
  refine ⟨fun i => Option.elim i u f,fun x hx y hy he => ?_⟩
  change f x = f y at he
  simp only [f,dite_eq_left hx,dite_eq_left hy] at he
  exact congrArg Subtype.val (e.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)))

theorem large (h : Ratio p k) (g D : ℕ) (S : Finset V) :
    ∃ B : Slot V, CanInstall p k g D True B ∧
      Fintype.card B.X = 8*p^2*((D+1)^g+S.card) ∧
      ∀ x ∈ S, ∀ y ∈ S, B.atPort (some x) = B.atPort (some y) → x = y := by
  have hp := h.three
  have hp' : 0 < p := by omega
  have : NeZero p := ⟨hp'.ne'⟩
  have : Fact (1 < p) := ⟨by omega⟩
  let n := 8*p*((D+1)^g+S.card)
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨a,ha⟩ := ports S hn ((Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*p)))
  let B : Slot V := ⟨Point (ZMod p) n,inferInstance,inferInstance,fun i => (0,a i)⟩
  refine ⟨B,?_,?_,fun x hx y hy e => ha _ hx _ hy (congrArg Prod.snd e)⟩
  · intro U _ H e hw hd
    obtain ⟨J,hl,hj,hw'⟩ := ambient (ZMod.card p).le hp' (circle p k)
      (r := (D+1)^g+S.card) (Nat.le_add_right ..) rfl H e hw hd
    let φ : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
    let C : (circle p k).Coloring (Fin p) := Coloring.mk φ (fun he => φ.injective.ne he.ne)
    have ht (f : FracColoring (circle p k)) (hf : f.weight = (p:ℝ)/k) (x : ZMod p) :
        f.TightAt x := tight_image h (⟨id,fun e => e⟩ : circle p k →g circle p k) f hf x
    refine ⟨J,⟨hl.connected hp' hn (Rings.connected h),?_,?_,?_,?_⟩,hj,hw'⟩
    · intro _
      exact (Distant.circle_lower h).trans_eq (hl.chi hp' hn C).symm
    · intro _ f hf x
      exact (hl.mark hp' hn C (fun u hu => ht u hu x.1) f hf).1 x.2
    · intro Ω _ _ s he f i
      by_cases hs : 0 < s
      · have hr : (Fintype.card Ω:ℝ)/s = (p:ℝ)/k := by
          rw [div_eq_div_iff (by positivity) (by exact_mod_cast h.den.ne'),mul_comm _ (k:ℝ)]
          exact_mod_cast he.symm
        obtain ⟨u,hu⟩ := hl.named hp' hn C ht f hs hr
        exact (hu _).trans (hu (B.atPort none)).symm
      · have hf (x) := card_eq_zero.mp ((f.size x).trans (Nat.eq_zero_of_not_pos hs))
        rw [hf,hf]
    · intro Ω _ _ s he A ha
      obtain ⟨f,hf⟩ := ((circle_fold h s).pad ((rounded h.den).mpr he)).prescribe
        rfl (0 : ZMod p) ha
      exact ⟨f.pull Prod.fst (fun _ _ e => hl.projects e),fun _ => hf⟩
  · simp only [B,Point,Fintype.card_prod,ZMod.card,Fintype.card_fin,n]; ring

end FracDenom.Canopy
