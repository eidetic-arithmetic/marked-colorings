/-
A one-spare guarantee through a finite horizon gives all-scale
approximation at the visible terminals of an arbitrary graph.
-/
import FracDenom.TrayRound

open Finset SimpleGraph
namespace FracDenom.Tray
open Diagram

variable {J R V : Type} [Fintype R] {m L s d B Q : ℕ} {M : Family J m}
    {T : Finset J} {z : Fin m → ℕ} {G : SimpleGraph V} {a : V} {b : Fin m → V}

def horizon (k B L : ℕ) := max L (k*B*(1+L))

theorem reserve (A : ListOf M R) (hb : ∀ r, (A.gen r).1 ≤ B)
    (hd : 0 < d) (hz : ∀ i, z i ≤ s) (e : Within (M T) L s d z) :
    ∃ p ∈ M T, p.1 ≤ s ∧ s-p.1 ≤ d*horizon (Fintype.card R) B L ∧
      ∀ i, p.2 i ≤ z i ∧ z i ≤ p.2 i + (s-p.1) := by
  rcases e with h | ⟨x,hx,he⟩
  · refine ⟨0,(M T).zero_mem,Nat.zero_le _,?_,fun i => by simp [hz i]⟩
    simpa [horizon] using h.trans
      ((mul_comm L d).le.trans (Nat.mul_le_mul_left _ (le_max_left _ (Fintype.card R*B*(1+L)))))
  obtain ⟨t,ht,rfl⟩ := A.from_hull hx
  let y (r) := (s:ℝ)*t r
  have hw : A.Weights T s y := by simpa only [mul_one] using ht.scale (Nat.cast_nonneg s)
  let n := retain (L*d) y
  let v (r) := (A.gen r).1
  let f (i) (r) := (A.gen r).2 i
  let p := ∑ r, n r • A.gen r
  have hm : p ∈ M T := by
    refine (A.span T _).mpr ⟨n,fun r hr => hw.active r fun hh => hr ?_,rfl⟩
    simp [n,retain,hh]
  have hp : p.1 = ∑ r, n r * v r := by simp [p,Prod.fst_sum,v]
  have hp' (i) : p.2 i = ∑ r, n r * f i r := by simp [p,Prod.snd_sum,f]
  have hh := leftover hw.pos (L*d) v hb hw.total
  change (∑ r, n r * v r) ≤ s ∧ s ≤ (∑ r, n r * v r) + _ at hh
  rw [← hp] at hh
  refine ⟨p,hm,hh.1,?_,?_⟩
  · apply le_trans (Nat.sub_le_iff_le_add'.mpr hh.2)
    calc
      _ ≤ Fintype.card R * B * (d+L*d) := by gcongr; omega
      _ = d * (Fintype.card R * B * (1+L)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d (le_max_right ..)
  intro i
  have hi := abs_le.mp (he i)
  have hg : s * A.observation t i = ∑ r, y r * (f i r:ℝ) := (A.scale_obs t s i).symm
  rw [hg] at hi
  constructor
  · rw [hp']
    exact fits hw.pos _ (by linarith)
  have hcomp : ∑ r, y r * (↑(v r - f i r : ℕ):ℝ) ≤ ↑(s-z i:ℕ)+↑(L*d:ℕ) := by
    have ht' : ∑ r, y r * (v r:ℝ) = s := hw.total
    have hv (r) : f i r ≤ v r := A.bounded r i
    simp only [Nat.cast_sub (hv _),Nat.cast_sub (hz i),mul_sub,sum_sub_distrib,ht']
    linarith
  have hn := fits hw.pos (fun r => v r - f i r) hcomp
  have hu : p.1 = (∑ r, n r * (v r - f i r)) + p.2 i := by
    rw [hp,hp',← sum_add_distrib]
    exact sum_congr rfl fun r _ => by rw [← mul_add,Nat.sub_add_cancel (A.bounded r i)]
  change ∑ r, n r * (v r - f i r) ≤ s - z i at hn
  have := hz i
  omega

theorem near (A : ListOf M R) (hb : ∀ r, (A.gen r).1 ≤ B)
    (hq : horizon (Fintype.card R) B L ≤ Q) (ha : OpenBox G a b Q)
    (hf : ∀ s z, (s,z) ∈ M T → Occurs G a b s (3*s) z)
    (hd : 0 < d) (hz : ∀ i, z i ≤ s) (e : Within (M T) L s d z) :
    Occurs G a b s (3*s+d) z := by
  obtain ⟨p,hp,hs,ht,hi⟩ := reserve A hb hd hz e
  obtain ⟨k,hk,he⟩ := ha.extend (hf p.1 p.2 hp) (ht.trans (Nat.mul_le_mul_left _ hq)) hi
  rw [Nat.add_sub_of_le hs] at hk he
  exact he.pad hk

end FracDenom.Tray
