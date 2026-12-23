/-
Least majorants when attainment holds, and no minimal majorants when it fails.
-/
import FracDenom.HigherApprox

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

def Prefix (h : ℕ → ℕ) :=
  ∀ L, ∃ u, Price u ∧ h ≤ u ∧ ∀ i ≤ L, u i = h i

theorem Prefix.series (w : Prefix h) : PriceSeries h := by
  obtain ⟨u,a,_,b⟩ := w 0
  refine ⟨(b 0 le_rfl).symm.trans (Levels.series a).zero,?_⟩
  intro i j
  obtain ⟨v,a,_,b⟩ := w (i+j)
  rw [← b (i+j) le_rfl,← b i (by omega),← b j (by omega)]
  exact a.subadd i j

theorem Prefix.rise (w : Prefix h) (hc : 3 ≤ c) (hl : Floor c h) : Rise h := by
  intro i
  obtain ⟨v,a,e,b⟩ := w (i+1)
  rw [← b (i+1) le_rfl,← b i (by omega)]
  exact rising hc a (fun i => (hl i).trans (e i)) i

variable (a : Band c f h)
include a

theorem Band.prefix_iff (hc : 3 ≤ c) : Prefix h ↔ PriceSeries h ∧ Rise h := by
  refine ⟨fun w => ⟨w.series,w.rise hc a.above⟩,?_⟩
  rintro ⟨y,z⟩ L
  by_cases e : Levels.Touch c h
  · exact ⟨_,a.sufficient hc y z (fun _ => e),le_rfl,fun _ _ => rfl⟩
  have k := Nat.succ_pos L
  exact ⟨_,a.lift hc y z k,fun _ => le_max_left ..,
    fun i w => a.agree e k i (Nat.le_succ_of_le w)⟩

theorem Band.minor (hc : 3 ≤ c) (g : Price u) (l : h ≤ u) :
    repair h ≤ u := least l (rising hc g (fun s => (a.above s).trans (l s)))

theorem Band.exists_least (hc : 3 ≤ c) (hs : PriceSeries h)
    (y : Levels.Touch c f → Levels.Touch c (repair h)) :
    Price (repair h) ∧ h ≤ repair h ∧ ∀ u, Price u → h ≤ u → repair h ≤ u :=
  ⟨(a.corrected hc).sufficient hc (repair_series hs) (a.repaired_rise hc) y,
    at_least h,fun _ => a.minor hc⟩

theorem Band.no_min (hc : 3 ≤ c) (hs : PriceSeries h)
    (y : Levels.Touch c f) (n : ¬Levels.Touch c (repair h)) (g : Price u) (l : h ≤ u)
    (L : ℕ) : ∃ k > L, Price (approach (repair h) c k) ∧
      h ≤ approach (repair h) c k ∧ approach (repair h) c k < u ∧
      ∀ i ≤ L, approach (repair h) c k i = repair h i := by
  have b := a.corrected hc
  have z := a.minor hc g l
  have w : ¬Levels.Touch c u := by
    rintro ⟨i,e,m⟩
    exact n ⟨i,e,((z i).trans_eq m).antisymm (b.above _)⟩
  obtain ⟨p,hp,hg⟩ := enough g (fun s => (b.above s).trans (z s)) w
  have v : repair h < u := lt_of_le_of_ne z fun e => n (b.necessary (e.symm ▸ g) y)
  obtain ⟨s,r⟩ := Splice.witness v
  let k := L+p+s
  have pk : p ≤ k := by unfold k; omega
  have hk := hp.trans_le pk
  refine ⟨k,by unfold k; omega,b.lift hc (repair_series hs) (a.repaired_rise hc) hk,
    fun _ => (at_least h _).trans (le_max_left ..),?_,
    fun i e => b.agree n hk i (by unfold k; omega)⟩
  refine ⟨fun i => max_le (z i) ((Higher.reverse hp pk i).trans (hg i)),fun e => ?_⟩
  have := e s
  rw [b.agree n hk s (by unfold k; omega)] at this
  exact r.not_ge this

end FracDenom.Higher
