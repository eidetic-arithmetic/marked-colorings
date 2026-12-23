/-
A large intersection record splits, even when its two counts
are not extrema of the real image.
-/
import FracDenom.PairEntry
import FracDenom.BagRecord

open SimpleGraph
namespace FracDenom.PairTable
open LPBasis FracDenom.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {m z t k : ℕ} {f : FracColoring G}

theorem extract (a b : V) (hp : f.weight = 8/3) (hk : 0 < k)
    (hc : Clears k f.w) (ht : ∀ v, f.TightAt v) :
    ∃ m z, k = 3*m ∧ entry G a b m z ∧ (k:ℝ)*events (pair a b) f () = z := by
  obtain ⟨n,F,e,rfl⟩ := exact_record hk hc ht
  have l : 8*k = 3*n := by
    have h : (8:ℝ)*k = 3*n := by rw [hp] at e; linarith
    exact_mod_cast h
  refine ⟨k/3,F.joint a b,by omega,entry.of_fold F (by omega) (by rw [Fintype.card_fin]; omega) rfl,?_⟩
  rw [pair_eq,F.fractional_event,mul_div_cancel₀ _ (by positivity)]

theorem entry.split (g : entry G a b m z) (p : fracChromaticNumber G = 8/3)
    (w : TreewidthLE (G ⊔ edge a b) t) (h : size t (Fintype.card V) < 3*m) :
    ∃ i j x y, 0 < i ∧ 3*i ≤ height t (Fintype.card V) ∧ 0 < j ∧
      m = i+j ∧ z = x+y ∧ entry G a b i x ∧ entry G a b j y := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨F,rfl⟩ := g
  have l : 0 < 3*m := by omega
  have d : (F.fractional l).weight = fracChromaticNumber G := by
    rw [F.fractional_weight,Fintype.card_fin,p]
    have e : 0 < m := by omega
    push_cast; field_simp
  obtain ⟨u,v,A,B,hu,hb,hv,s,ga,gb,pa,pb,ft,e⟩ :=
    records w le_sup_left (pair_local G a b) d (cleared F l) h
  obtain ⟨i,x,ei,gi,ex⟩ := extract a b (pa.trans p) hu ga
    (fun z => (ft z (F.fractional_tight l z)).1)
  obtain ⟨j,y,ej,gj,ey⟩ := extract a b (pb.trans p) hv gb
    (fun z => (ft z (F.fractional_tight l z)).2)
  specialize e ()
  rw [ex,ey,pair_eq,F.fractional_event,mul_div_cancel₀ _ (by positivity)] at e
  exact ⟨i,j,x,y,by omega,by omega,by omega,by omega,by exact_mod_cast e,gi,gj⟩

end FracDenom.PairTable
