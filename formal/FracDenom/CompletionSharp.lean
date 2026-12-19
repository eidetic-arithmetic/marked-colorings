/-
Two different sharp examples. One prescribed row already allows
any first completion divisor. Two prescribed rows allow finite
freedom of superexponential length, at the exact base price.
-/
import FracDenom.CompletionMargins
import FracDenom.ReleaseTest

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p k u v L q : ℕ} {x y : V}

def singleRow : Unit → Finset (Fin 3) := fun _ => {0}

theorem one_row (G : SimpleGraph V) (x : V) (t : ℕ) :
    Plan G (fun _ : Unit => x) (fun _ => 1) (data singleRow) t 0 ↔ HasFold G t (3*t) := by
  have hn : ∑ b, data singleRow b = 3 := (data_total _).trans (Fintype.card_fin _)
  let z := Sample.pack 1 0 (data singleRow)
  have h : Sample.Good 3 1 (fun _ => True) z := by
    exact ⟨show 3*1+0 = 1*(∑ b, data singleRow b) by rw [hn],
      fun i => (data_count singleRow i).trans (by simp [singleRow,z,Sample.grade,Sample.pack]),
      fun _ _ => trivial⟩
  have ht : t • z ∈ Sample.space 3 1 (fun _ => True) := AddSubmonoid.nsmul_mem _ h _
  obtain ⟨X,hX,he⟩ := Sample.lists (show Sample.Good 3 1 (fun _ => True) (t • z) from ht)
  obtain ⟨hg,hw,hd⟩ := Sample.scale (x := z) t
  have hv : Sample.width (t • z) = t*3+0 := hw.trans (by rw [add_zero,show Sample.width z = 3 from hn])
  rw [assignment hn ((Fintype.card_fin _).trans hv) X (he.trans (hd.trans histogram_zero.symm)),
    mul_one,mul_comm 3]
  constructor
  · rintro ⟨f,_⟩
    exact ⟨_,inferInstance,(Fintype.card_fin _).trans hv,⟨f⟩⟩
  · intro hf
    have hq : (X ()).card = t := (hX ()).trans (hg.trans (mul_one t))
    obtain ⟨f,hf⟩ := hf.prescribe ((Fintype.card_fin _).trans hv) x hq
    exact ⟨f,fun i => by cases i; exact hf⟩

theorem sharp_completion (q : ℕ) (hq : 0 < q) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x : V),
      G.Connected ∧ (∀ v, TriangleAt G v) ∧ DegLE G 4 ∧ fracChromaticNumber G = 3 ∧
      SplitPlan G (fun _ : Unit => x) (fun _ => 1) (data singleRow) ∧
      (∀ t, Plan G (fun _ : Unit => x) (fun _ => 1) (data singleRow) t 0 ↔ q ∣ t) ∧
      (Fintype.card V:ℝ) ≤ Base3.uniformConstant * Base3.forcingSize q := by
  obtain ⟨V,i,j,G,hg,ht,hc,hd,_,he,hn⟩ := Direct.first_fold q hq
  obtain ⟨x⟩ := hg.nonempty
  have hm (t) : Plan G (fun _ : Unit => x) (fun _ => 1) (data singleRow) t 0 ↔ q ∣ t := by
    rw [one_row,← he,TightFold,hc]
    constructor
    · exact fun h => ⟨_,h,by push_cast; rfl⟩
    · rintro ⟨n,hf,hw⟩
      have : n = 3*t := by exact_mod_cast hw
      rwa [← this]
  exact ⟨V,i,j,G,x,hg,ht,hd,hc,((hm q).mpr (dvd_refl q)).split hq,hm,hn⟩

def pair (x y : V) (i : Bool) := if i then y else x

theorem pair_free (h : Ratio p k) (e : Band p k u v L G x y) :
    Free G (pair x y) p k L := by
  intro Ω i j s hs hl hn X hX
  have hb := (card_le_card (inter_subset_left (s₁ := X false) (s₂ := X true))).trans_eq (hX false)
  have hf := Occurs.pad (e.free s hs hl _ hb) ((Distant.extra_iff h).mpr hn)
  obtain ⟨f,hf,hg⟩ := (PairSets.iff (G := G) (a := x) (b := y) (hX false) (hX true)).mpr hf
  exact ⟨f,fun b => by cases b; exact hf; exact hg⟩

theorem pair_finite (h : Ratio p k) (e : Realization p k u v L G x y)
    (hu : 0 < u) (hv : 0 < v) (hl : 0 < L) : ¬∀ n, Free G (pair x y) p k n := by
  intro he
  let N := Fintype.card V
  let r := N^N+1
  have hr : 0 < r := Nat.succ_pos _
  have hg := (e.veto h.den hv hu hl e.distinct).1
  have ht : HasFold (G ⊔ edge x y) (k*r) (p*r+1) := by
    have hh := (extra_strict h (k*r))
    rw [extra_mul h] at hh
    have ht : 2*(k*r) ≤ Fintype.card (Fin (p*r+1)) := by
      rw [Fintype.card_fin,← mul_assoc]
      exact (Nat.mul_le_mul_right r h.room.le).trans (Nat.le_succ _)
    obtain ⟨A,B,ha,hb,hd⟩ := Distant.two_sets ht
    let X (b : Bool) := if b then B else A
    obtain ⟨f,hf⟩ := he r (Nat.mul_pos h.den hr) le_rfl
      (by rw [Fintype.card_fin]; exact hh) X (fun b => by cases b; exact ha; exact hb)
    have hw : f.joint x y = 0 := by
      rw [Fold.joint,show f.colors x = A from hf false,show f.colors y = B from hf true]
      simp [Finset.disjoint_iff_inter_eq_empty.mp hd]
    exact ⟨_,inferInstance,Fintype.card_fin _,⟨f.join hw⟩⟩
  have hd : Rise p k r (fracChromaticNumber (G ⊔ edge x y)) := ⟨hg,upper h.den hr ht⟩
  have hm : (N^N+1)^2 ≤ N^N := hd.bound h.den hr
  nlinarith

theorem sharp_release (h : Ratio p k) (hl : 0 < L) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Realization p k 1 1 L G x y ∧ Free G (pair x y) p k L ∧
      (¬∀ r, Free G (pair x y) p k r) ∧
      (Fintype.card V:ℝ) ≤ budget p k 1 L := by
  obtain ⟨V,i,j,G,x,y,e,hn⟩ := interval h (v := 1) (u := 1)
    (by decide) le_rfl (by decide) hl
  exact ⟨V,i,j,G,x,y,e,pair_free h e.toBand,pair_finite h e (by decide) (by decide) hl,hn⟩

theorem completion_cost {M : Type} [Fintype M] [DecidableEq M] {a : M → V}
    {z : Word M → ℕ} {d : V → ℕ} (hq : 1 < q) (hx : SplitPlan G a d z)
    (he : ∀ t, 0 < t → Plan G a d z t 0 → q ≤ t) :
    Base3.forcingSize q ≤ 4*((hidden a).card:ℝ) := by
  obtain ⟨t,ht,hb,hp⟩ := hx.integral
  have hd : q ≤ limit a := (he _ ht hp).trans hb
  have hm : 2 ≤ (hidden a).card := by
    unfold limit LPBasis.rayBound at hd
    by_contra! h
    interval_cases (hidden a).card <;> norm_num at hd <;> omega
  exact Base3.forcingSize_lower hm (Nat.zero_lt_of_lt hq)
    (by rw [sq]; exact Nat.le_sqrt.mp hd)

end FracDenom.Tables
