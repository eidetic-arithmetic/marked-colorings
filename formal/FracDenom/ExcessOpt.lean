/-
A tight fold at bounded excess. The numerator of the distance
from two, even before dividing out the replication common to
this tight fold, depends only on the cycle rank.
-/
import FracDenom.ExcessSplit
import FracDenom.TwoCost
import FracDenom.Reach

open SimpleGraph Finset
namespace FracDenom.Excess
open Tables Tables.Across LPBasis

variable {M V : Type} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {G : SimpleGraph V} {a : M → V} {x : Record M} {k n r d p q t : ℕ}

theorem fold_of_record (hx : x ∈ laws G a) : HasFold G x.1 (Across.size x) := by
  obtain ⟨Ω,h,_,F,hf,_⟩ := Across.mem.mp hx
  exact ⟨Ω,h,hf,⟨F⟩⟩

theorem lower (hx : x ∈ laws G a) :
    fracChromaticNumber G * x.1 ≤ (Across.size x : ℝ) := by
  by_cases hp : x.1 = 0
  · simp [hp]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < x.1)).mp
    ((fold_of_record hx).ratio (by omega))

theorem tight_part {u v : Record M} (hu : u ∈ laws G a) (hv : v ∈ laws G a)
    (ht : (Across.size (u+v) : ℝ) = fracChromaticNumber G * (u+v).1) :
    (Across.size u : ℝ) = fracChromaticNumber G * u.1 := by
  rw [show Across.size (u+v) = Across.size u + Across.size v from by
    simp [Across.size,Finset.sum_add_distrib],Nat.cast_add,Prod.fst_add,Nat.cast_add,mul_add] at ht
  exact le_antisymm (by linarith [lower hv]) (lower hu)

variable [Fintype G.edgeSet]

theorem small_optimum (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (hχ : 2 < fracChromaticNumber G) :
    ∃ k d : ℕ, 0 < k ∧ 0 < d ∧ d ≤ rayBound (5*r+1) ∧ HasFold G k (2*k+d) ∧
      ((2*k+d:ℕ) : ℝ) = fracChromaticNumber G * k := by
  classical
  obtain ⟨s,hs,⟨n,hf,hc⟩,_⟩ := small_tight_fold G
  have hp : 2*s < n := by
    have h : (2:ℝ)*s < n := (mul_lt_mul_of_pos_right hχ (by positivity)).trans_eq hc.symm
    exact_mod_cast h
  let b := bound r (Fintype.card Empty) + 1
  let a : Empty → V := Empty.elim
  obtain ⟨Ω,t,hΩ,⟨F⟩⟩ := hf.mul b
  let x := (b*s, Tables.observe a F.mult)
  have hx : x ∈ laws G a := Across.assign F
  have hn : Across.size x = b*n := by
    unfold x
    rw [data_of_fold]
    exact (data_total _).trans hΩ
  have he : Across.size x = 2*x.1 + b*(n-2*s) := by
    rw [hn,Nat.mul_sub,Nat.mul_left_comm b 2]
    change b*n = 2*(b*s)+_
    have hh := Nat.mul_le_mul_left b hp.le
    rw [Nat.mul_left_comm b 2] at hh
    omega
  have hd : bound r (Fintype.card Empty) < b*(n-2*s) := by
    have h := Nat.mul_le_mul_left b (show 1 ≤ n-2*s by omega)
    rw [mul_one] at h
    exact Nat.lt_of_succ_le h
  obtain ⟨u,v,j,hx',hu,hv,hu',_,hj,hb,_⟩ := separate hg hr hx he hd
  have ht : (Across.size (u+v) : ℝ) = fracChromaticNumber G * (u+v).1 := by
    rw [hx',hn,Nat.cast_mul,hc]
    change _ = _ * ((b*s : ℕ) : ℝ)
    rw [Nat.cast_mul]
    ring
  have h := tight_part hu hv ht
  have hf' := fold_of_record hu
  rw [hu'] at h hf'
  have hpos : 0 < u.1 := by
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn,hj.ne'] at h
  have he' : rows r (Fintype.card Empty) = 5*r+1 := by
    simp [rows,Excess.sites,Excess.links]
    omega
  rw [he'] at hb
  exact ⟨_,_,hpos,hj,hb,hf',h⟩

omit [Fintype V] [DecidableEq V] [Fintype G.edgeSet] in
theorem chain_bound (ht : Two.Loop G t) (hf : HasFold G k (2*k+d)) : k ≤ t*d := by
  classical
  obtain ⟨i,w,hw⟩ := ht
  obtain ⟨Ω,T,hN,⟨F⟩⟩ := hf
  exact (Two.necessary (G := G) (i := i) (j := i) (s := k) (δ := d) (z := F.joint i i)
    ⟨Ω,T,inferInstance,F,hN,fun _ => rfl⟩).2.1 w hw

theorem denominator (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (hχ : 2 < fracChromaticNumber G) (he : fracChromaticNumber G = (p:ℝ)/q)
    (hq : 0 < q) (hc : p.Coprime q) :
    2*q < p ∧ p - 2*q ≤ rayBound (5*r+1) ∧
      ∀ t, Two.Loop G t → q ≤ t * (p - 2*q) := by
  obtain ⟨k,d,hk,hd,hb,hf,ht⟩ := small_optimum hg hr hχ
  rw [he] at hχ ht
  have hp : 2*q < p := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < q)).mp hχ
  have hh : (2*k+d)*q = p*k := by
    rw [div_mul_eq_mul_div] at ht
    exact_mod_cast (eq_div_iff (by positivity : (q:ℝ) ≠ 0)).mp ht
  have hqk : q ∣ k := hc.symm.dvd_of_dvd_mul_left (by rw [← hh]; exact dvd_mul_left ..)
  have hq' := Nat.le_of_dvd hk hqk
  have hid : (p-2*q)*k = d*q := by
    rw [Nat.sub_mul]
    apply Nat.sub_eq_of_eq_add
    nlinarith
  refine ⟨hp,?_,fun t hm => ?_⟩
  · have := Nat.mul_le_mul_left (p-2*q) hq'
    rw [hid] at this
    exact (Nat.le_of_mul_le_mul_right this hq).trans hb
  have ht' := Nat.mul_le_mul_left (p-2*q) (chain_bound hm hf)
  rw [hid] at ht'
  exact Nat.le_of_mul_le_mul_right (by nlinarith : q*d ≤ t * (p-2*q) * d) hd

theorem events (hg : G.Connected) (hr : G.edgeFinset.card + 1 ≤ Fintype.card V + r)
    (hχ : 2 < fracChromaticNumber G) (ht : Two.Loop G t) {E : Finset (Finset V)}
    (he : Two.ConstantEvent G E p q) (hq : 0 < q) (hc : p.Coprime q) :
    q ≤ t * rayBound (5*r+1) := by
  obtain ⟨k,d,hk,_,hb,hf,h⟩ := small_optimum hg hr hχ
  have hd := he.dvd hq hc hk ⟨_,hf,h⟩
  exact (Nat.le_of_dvd hk hd).trans ((chain_bound ht hf).trans (Nat.mul_le_mul_left _ hb))

end FracDenom.Excess
