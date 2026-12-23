/-
Pairs that agree in every tight coloring, on a three-colorable graph.
One spare symbol eventually stops permitting disjointness. At that first
failure the entire spectrum of the one-edge extension is determined.
-/
import FracDenom.FirstSeparation
import FracDenom.BoardLaws
import FracDenom.FixedFace

open SimpleGraph Finset
namespace FracDenom
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b : V} {k n s z L : ℕ}

theorem pairCount.join_iff [Fintype V] [DecidableEq V] (hne : a ≠ b) :
    pairCount G a b s n 0 ↔ HasFold (G ⊔ edge a b) s n := by
  classical
  constructor
  · rintro ⟨Ω,i,j,f,hn,hf⟩
    exact ⟨Ω,i,hn,⟨f.join (hf ())⟩⟩
  · rintro ⟨Ω,i,hn,⟨g⟩⟩
    let f : Fold G Ω s := g.pull id (fun _ _ h => Or.inl h)
    exact ⟨Ω,i,inferInstance,f,hn,fun _ => f.joint_zero.mpr
      (g.separate (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩)))⟩

theorem pairCount.retract (i : G →g H) (r : H →g G) (hr : Function.LeftInverse r i) :
    pairCount H (i a) (i b) s n z ↔ pairCount G a b s n z := by
  constructor
  · exact Occurs.pull i (fun _ _ e => i.map_adj e) a (Direct.single b)
  · intro h
    apply Occurs.pull r (fun _ _ e => r.map_adj e) (i a) (Direct.single (i b))
    simpa [pairCount,Direct.single,hr _] using h

structure Synchrony (G : SimpleGraph V) (a b : V) : Prop where
  distinct : a ≠ b
  left : TriangleAt G a
  right : TriangleAt G b
  tight : ∀ s z, pairCount G a b s (3*s) z ↔ z = s

namespace Synchrony
variable [Fintype V] [DecidableEq V] (h : Synchrony G a b)
include h

omit [Fintype V] [DecidableEq V] in
theorem three (s : ℕ) : LeastFold G s (3*s) := by
  obtain ⟨Ω,i,_,f,hn,-⟩ := (h.tight s s).mpr rfl
  refine ⟨⟨Ω,i,hn,⟨f⟩⟩,?_⟩
  rintro _ ⟨A,j,rfl,⟨g⟩⟩
  classical
  exact g.lower h.left

theorem chi : fracChromaticNumber G = 3 := by
  have he := (h.three 1).1.ratio (by decide)
  exact le_antisymm (by simpa using he) h.left.chi

theorem mass (f : FracColoring G) (hf : f.weight = 3) : eventMass f.w {a} {b} = 1 := by
  have hw : f.weight = ((2+1:ℕ) : ℝ) := by norm_num [hf]
  apply f.induction_on_scale hw (fun y t => eventMass y {a} {b} = t) (by simp [eventMass])
  intro t _ _ l _ _ y q hy r _
  have he : intEvent l.w {a} {b} = t :=
    (h.tight t _).mp (Occurs.ofInt h.left (fun _ => h.right) l (fun _ => rfl))
  unfold eventMass at hy ⊢
  unfold intEvent at he
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,hy,he]

theorem positive : 3 < fracChromaticNumber (G ⊔ edge a b) := by
  have hd := disjoint_singleton.mpr h.distinct
  have ht := lt_fracChromaticNumber_joinAB (G := G) hd
    (fun f hf => (h.mass f (hf.trans h.chi)).symm ▸ zero_lt_one)
  rwa [h.chi,PortChain.singleton_join_eq] at ht

theorem first (hL : 0 < L) (hb : ∀ t, 0 < t → t ≤ L → pairCount G a b t (3*t+1) 0) :
    ∃ k, L < k ∧ FirstSeparation G a b k ∧
      (k-1)^2 ≤ Fintype.card V ^ Fintype.card V := by
  classical
  let P (t : ℕ) := 0 < t ∧ ¬ pairCount G a b t (3*t+1) 0
  have hx : ∃ t, P t := by
    let B := Fintype.card V ^ Fintype.card V
    refine ⟨B+1,Nat.succ_pos _,fun h' => ?_⟩
    have hle := gap_bound (Nat.succ_pos B) h.positive
      (Occurs.veto h' (Nat.succ_pos B) (i := ()) rfl)
    change (B+1)^2 ≤ B at hle
    nlinarith
  let k := Nat.find hx
  obtain ⟨hk,hf⟩ : P k := Nat.find_spec hx
  have he : L < k := lt_of_not_ge fun he => hf (hb k hk he)
  have ht (t) (ht : 0 < t) (ht' : t < k) : pairCount G a b t (3*t+1) 0 := by
    by_contra hn
    exact Nat.find_min hx ht' ⟨ht,hn⟩
  have hp : 0 < k-1 := by omega
  exact ⟨k,he,⟨h.left,h.tight,by omega,ht,hf⟩,
    gap_bound hp h.positive (Occurs.veto (ht _ hp (by omega)) hp (i := ()) rfl)⟩

theorem price (hs : 0 < s) (hp : pairCount G a b s (3*s+1) 0) :
    LeastFold (G ⊔ edge a b) s (3*s+1) := by
  refine ⟨(pairCount.join_iff h.distinct).mp hp,fun n hn => ?_⟩
  have h0 := (pairCount.join_iff h.distinct).mpr hn
  have hl := (h0.bounds h.left).2
  have ht : n ≠ 3*s := fun e => hs.ne ((h.tight s 0).mp (e ▸ h0))
  omega

end Synchrony

theorem FirstSeparation.price [Fintype V] [DecidableEq V] (h : FirstSeparation G a b k) (hne : a ≠ b) :
    LeastFold (G ⊔ edge a b) k (3*k+2) :=
  ⟨(pairCount.join_iff hne).mp h.first_price.1,
    fun n hn => h.first_price.2 n ((pairCount.join_iff hne).mpr hn)⟩

namespace Direct.RangeForces
variable [Fintype V] [DecidableEq V] (h : RangeForces G a b 1 1 L)
include h

theorem sync : Synchrony G a b :=
  ⟨h.distinct,h.triangles _,h.triangles _,h.tight_count⟩

theorem first_separation (hL : 0 < L) :
    ∃ k, L < k ∧ FirstSeparation G a b k ∧
      (k-1)^2 ≤ Fintype.card V ^ Fintype.card V :=
  h.sync.first hL (fun t ht he => h.box t ht he (fun _ => 0) (fun _ => Nat.zero_le _))

end Direct.RangeForces
end FracDenom
