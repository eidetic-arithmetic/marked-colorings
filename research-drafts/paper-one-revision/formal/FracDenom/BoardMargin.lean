/-
The zero-or-one excess over a rounded fractional solution survives the array.
This uses no triangle or neighborhood assumption on the exposed terminals.
-/
import FracDenom.BoardSpare
import FracDenom.RoundPolytope

open Finset SimpleGraph
namespace FracDenom

theorem Occurs.of_noSlack {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : I → V} {s : ℕ} {z : I → ℕ}
    (ha : NoSlack G 3 a) (hb : ∀ i, NoSlack G 3 (b i))
    (l : IntColoring G 3 s) (hl : ∀ i, intEvent l.w {a} {b i} = z i) :
    Occurs G a b s (3*s) z := by
  obtain ⟨g,hg,hP⟩ := list_of_counts l.w l.total
  let C : V → Finset (Fin (3*s)) := fun v => univ.filter fun k => v ∈ g k
  have hd : ∀ ⦃v w⦄, G.Adj v w → Disjoint (C v) (C w) := by
    intro v w e; rw [Finset.disjoint_left]
    intro k hv hw
    exact l.indep _ (hg k) (mem_filter.mp hv).2 (mem_filter.mp hw).2 e.ne e
  have hcov (v : V) : s ≤ (C v).card := by
    unfold C; rw [hP (fun J => v ∈ J)]
    exact l.cover v
  obtain ⟨f,hf⟩ := Fold.trim C hcov hd
  have he (v) (ht : NoSlack G 3 v) : f.colors v = C v := by
    apply hf v
    by_cases hs : 0 < s
    · exact ht s hs C hcov hd
    have h := card_le_univ (C v)
    rw [Fintype.card_fin] at h
    omega
  refine ⟨Fin (3*s),inferInstance,inferInstance,f,Fintype.card_fin _,fun i => ?_⟩
  rw [Fold.joint, he _ ha, he _ (hb i), ← hl, intEvent, ← hP]
  congr 1; ext k
  simp [C,MeetsBoth,Finset.Nonempty]

namespace Board
variable {V U I J : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} {b : I → V}

def Spare (G : SimpleGraph V) (a : V) (b : I → V) : Prop :=
  ∀ (f : FracColoring G), f.weight = 3 → ∀ (s : ℕ) (z : I → ℕ),
    (∀ i, Near (s * eventMass f.w {a} {b i}) (z i)) → Occurs G a b s (3*s+1) z

structure Margin (G : SimpleGraph V) (a : V) (b : I → V) : Prop where
  triangle : ∃ v, TriangleAt G v
  left : NoSlack G 3 a
  right : ∀ i, NoSlack G 3 (b i)
  spare : Spare G a b

theorem Margin.restrict (h : Margin G a b) {v : J → I} (hv : Function.Injective v) :
    Margin G a (b ∘ v) := by
  refine ⟨h.triangle,h.left,fun j => h.right (v j),fun f hf s z hz => ?_⟩
  let u := fun i => s * eventMass f.w {a} {b i}
  have hu (i) : 0 ≤ u i := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ => f.nonneg _)
  obtain ⟨n,hn,he⟩ := Near.extend hu hv hz
  obtain ⟨Ω,j,k,F,hN,hF⟩ := h.spare f hf s n hn
  exact ⟨Ω,j,k,F,hN,fun i => (hF (v i)).trans (he i)⟩

theorem Margin.tight (h : Margin G a b) (s : ℕ) (z : I → ℕ) :
    Occurs G a b s (3*s) z ↔
      ∃ l : IntColoring G 3 s, ∀ i, intEvent l.w {a} {b i} = z i :=
  ⟨Occurs.toInt,fun ⟨l,hl⟩ => Occurs.of_noSlack h.left h.right l hl⟩

theorem Margin.minimum (h : Margin G a b) (f : FracColoring G) (hf : f.weight = 3)
    {s : ℕ} {z : I → ℕ} (hz : ∀ i, Near (s * eventMass f.w {a} {b i}) (z i))
    {P : Prop} [Decidable P] (ht : Occurs G a b s (3*s) z ↔ P) :
    LeastPalette G a b s z (if P then 3*s else 3*s+1) := by
  obtain ⟨v,hv⟩ := h.triangle
  have lower {k} (hc : Occurs G a b s k z) : 3*s ≤ k := by
    obtain ⟨Ω,_,_,g,rfl,-⟩ := hc
    exact g.lower hv
  split
  · exact ⟨ht.mpr ‹P›,fun _ hc => lower hc⟩
  · refine ⟨h.spare f hf s z hz,fun k hc => ?_⟩
    have hl := lower hc
    have hn : k ≠ 3*s := fun e => ‹¬P› (ht.mp (e ▸ hc))
    omega

theorem Tracks.margin {S : Type} [Fintype S] [DecidableEq S] {A : Layout S}
    (L : Tracks A V) (h : L.Covers G) (hs : Spare G a b) :
    Margin (L.network G) (L.tip a) (L.tip ∘ b) := by
  refine ⟨⟨_,L.triangular G a⟩,L.no_slack G a,fun i => L.no_slack G (b i),
    fun f hf s z hz => ?_⟩
  obtain ⟨g,hg,-,he⟩ := L.from_array h f hf
  apply L.occurs (Nat.le_succ _)
  exact hs g hg s z (fun i => by simpa only [fullLaw_pair he a (b i),id,Function.comp_apply] using hz i)

end Board

namespace Rounding
open Direct SectorProg
variable {U I : Type} [Fintype U] [DecidableEq U] {P : Count.Prog U}
set_option synthInstance.maxSize 10000

theorem core_spare (P : Count.Prog U) {v : I → U} (hv : Function.Injective v) :
    Board.Spare (graph (sys P)) alpha (fun i => beta (wv (v i))) := by
  intro f hf s z hz
  let u := fun j : U => eventMass f.w {alpha} {beta (wv j)}
  have hu : P.Sol 1 u := by
    obtain ⟨Ω,_,p,σ,hm,he⟩ := (transfer_real (sys P)
      (fun w => eventMass f.w (Sectors.markA) (Sectors.markB w))).mp ⟨f,hf,fun _ => rfl⟩
    simpa only [he,Sectors.markA,Sectors.markB,TableSystem.mark,image_singleton,u,alpha,beta]
      using SectorProg.sound P hm
  have hs := scale hu s
  obtain ⟨n,hn,he⟩ := Near.extend (fun j => (hs.2 j).1) hv hz
  have hband (w) := (counts hs hn w).band (bounded hs w).1
  obtain ⟨Ω,i,j,F,hF,ht⟩ := repair_core (sys P) (sample P _ n) (target P _) 1
    (ok hs hn) (target_eq hs) (fun w => Nat.ceil_le.mpr (bounded hs w).2)
    (fun w => (hband w).1) (fun w => (hband w).2)
  exact ⟨Ω,i,j,F,hF,fun k => (ht (wv (v k))).trans ((original hs hn _).trans (he k))⟩

end Rounding
end FracDenom
