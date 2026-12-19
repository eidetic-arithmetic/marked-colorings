/-
If every admissible direction is present, a single finite test
suffices for complete freedom above threshold, for every realization.
-/
import FracDenom.FullRemainder

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings Diagram

variable {M J V : Type} [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    [Fintype V] [DecidableEq V] {p k g L : ℕ} {D : Family J M}
    {G : SimpleGraph V} {e : J → V × V} {a : M → V}

omit [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V] in
theorem Free.mono {H : SimpleGraph V} (he : Free G a p k L) (h : H ≤ G) :
    Free H a p k L := by
  intro Ω i j s hs hl hn X hX
  obtain ⟨f,hf⟩ := he hs hl hn X hX
  exact ⟨f.pull id (fun _ _ hd => h hd),hf⟩

open Sample in
theorem Directions.test {H : AddSubmonoid (Record M)} (h : Ratio p k)
    (hd : Directions p k H) :
    ∃ L, 0 < L ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (a : M → V), (∀ t z, (t,z) ∈ H → Seen G a (k*t) (p*t) z) →
      Free G a p k L → ∀ L', Free G a p k L' := by
  let S : Word M → Prop := fun _ => True
  obtain ⟨F,hF,hspan⟩ := basis p k S
  obtain ⟨d,hp,ht⟩ := periods (S := S) h hd
  let L := (∑ x ∈ F, d x * grade x)+1
  have hl : ∑ x ∈ F, d x * grade x ≤ k*L :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h.den)
  refine ⟨L,Nat.succ_pos _,?_⟩
  intro V i j G a e he L' Ω r l s _ _ hn X hX
  have hx := encode X hX hn.le (S := S) (fun _ => trivial)
  obtain ⟨n,hnd⟩ := hspan _ hx
  have hs : 0 < Sample.slack (∑ x ∈ F, n x • x) := by
    rw [← hnd]
    exact Nat.sub_pos_of_lt hn
  have hr := release hF d hp hl he (fun x hx => ht V G a e x (hF _ hx)) n hs
  rw [← hnd] at hr
  change Seen G a s (∑ b, data X b) (data X) at hr
  rw [data_total] at hr
  exact (seen_named X).mp hr

theorem Regular.forever (h : Ratio p k) (hd : Regular p k D) (g : ℕ)
    (he : Directions p k (D univ)) :
    ∃ (I : Type) (_ : Fintype I) (A : ListOf p k D I) (V : Type) (_ : Fintype V)
      (_ : DecidableEq V) (G : SimpleGraph V) (e : J → V × V) (a : M → V),
      ∀ L, Machine A g L G e a := by
  obtain ⟨L,hL,ht⟩ := he.test h
  obtain ⟨I,i,A,V,r,l,G,e,a,B⟩ := hd.realize h g L hL
  have hp := ht V (select G e univ) a
    (fun t z => ((B.run univ).exact t z).mpr) (B.run univ).spare
  refine ⟨I,i,A,V,r,l,G,e,a,fun m => ⟨B.switches,B.marks,B.free,B.degree,B.wide,B.extra,?_⟩⟩
  intro T
  have q := B.run T
  exact ⟨q.connected,q.lower,q.tight,q.exact,q.real,
    Free.mono (hp m) (select_mono G e (subset_univ T))⟩

end FracDenom.Tables
