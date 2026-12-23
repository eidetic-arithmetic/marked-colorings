/-
Identify the multiset test with named fold extension. A table
can be scaled while adding an arbitrary number of unused letters.
-/
import FracDenom.CompletionPoint

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {M V Ω : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    [Fintype Ω] [DecidableEq Ω] {G : SimpleGraph V} {a : M → V}
    {p k s n t q e : ℕ} {z : Word M → ℕ}

theorem total_histogram (ht : ∑ b, z b = n) :
    ∑ b, histogram z q e b = q*n+e := by simp [histogram,sum_add_distrib,← mul_sum,ht]

omit [DecidableEq M] in
theorem histogram_zero : histogram z q 0 = q • z := by
  funext b; simp [histogram]

theorem seen_plan (ht : ∑ b, z b = n) :
    Plan G a (fun _ => s) z q e ↔ Seen G a (q*s) (q*n+e) (histogram z q e) := by
  constructor
  · rintro ⟨w,hw,hd,hz⟩
    have hh : ∑ I, w I = q*n+e := by rw [← mass a,hz,total_histogram ht]
    obtain ⟨g,hg,he⟩ := list_of_counts _ hh
    let c (v : V) := univ.filter fun i => v ∈ g i
    have hs (v) : (c v).card = q*s := (he _).trans (hd v)
    have hI (i) : G.IsIndepSet (g i : Set V) := by
      by_contra h; exact hg i (hw _ h)
    have hsep : ∀ ⦃u v⦄, G.Adj u v → Disjoint (c u) (c v) := by
      intro u v h
      exact Finset.disjoint_left.mpr (fun i hu hv => hI i
        (mem_filter.mp hu).2 (mem_filter.mp hv).2 h.ne h)
    let f : Fold G (Fin (q*n+e)) (q*s) := ⟨c,hs,hsep⟩
    have hm : f.mult = w := by
      have hc (i) : f.cls i = g i := by ext v; simp [f,Fold.cls,c]
      funext J
      simp only [Fold.mult,hc]
      rw [he (fun A => A = J)]
      simp [sum_filter]
    exact ⟨_,inferInstance,inferInstance,f,Fintype.card_fin _,by rw [hm,hz]⟩
  · rintro ⟨Ω,i,j,f,_,he⟩
    refine ⟨f.mult,fun I hI => ?_,fun v => ?_,he⟩
    · by_contra h
      obtain ⟨o,ho⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact hI ((mem_filter.mp ho).2 ▸ f.indep o)
    · rw [load,f.sum_mult (fun I => v ∈ I)]
      simp [f.size]

theorem plan_line (ht : ∑ b, z b = p*t) :
    Plan G a (fun _ => k*t) z q 0 ↔ q • (t,z) ∈ spectrum p k G a := by
  rw [seen_plan ht,histogram_zero,spectrum_iff,mul_left_comm q k,mul_left_comm q p,add_zero]
  rfl

theorem assignment (ht : ∑ b, z b = n) (hn : Fintype.card Ω = q*n+e) (X : M → Finset Ω)
    (hx : data X = histogram z q e) :
    Plan G a (fun _ => s) z q e ↔ ∃ f : Fold G Ω (q*s), ∀ i, f.colors (a i) = X i := by
  rw [seen_plan ht,← hn,← hx,seen_named]

theorem line_rescue (h : Ratio p k) (hf : Free G a p k s) (hv : Valid p k (t,z))
    (hl : (limit a + 1)*t ≤ s) :
    ∃ q, 0 < q ∧ q ≤ limit a ∧ q • (t,z) ∈ spectrum p k G a := by
  let r := limit a + 1
  have hr : 0 < r := Nat.succ_pos _
  let u := histogram z r 1
  have hu : ∑ b, u b = r*(p*t)+1 := total_histogram hv.total
  let y := Sample.pack (r*(k*t)) k u
  have hy : Sample.Good p k (fun _ => True) y := by
    refine ⟨?_,?_,fun _ _ => trivial⟩
    · change p*(r*(k*t)) + k = k*(∑ b, u b)
      rw [hu]; ring
    intro i
    change ∑ b ∈ univ.filter (fun b : Word M => b i), u b = r*(k*t)
    have hi : ∑ b ∈ univ.filter (fun b : Word M => b i), z b = k*t := hv.count i
    simp [u,histogram,sum_add_distrib,← mul_sum,hi,blank]
  have hp : Sample.slack y > 0 := h.den
  have hb : Sample.grade y ≤ k*s := by
    change r*(k*t) ≤ k*s
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hl
  have hs : Seen G a (r*(k*t)) (∑ b, u b) u := Sample.short hf hy hp hb
  rw [hu] at hs
  have he := (seen_plan (q := r) (e := 1) (s := k*t) hv.total).mpr hs
  obtain ⟨q,hq,hh,hp⟩ := he.rescue (by rw [one_mul]; exact Nat.lt_succ_self _)
  exact ⟨q,hq,hh,(plan_line hv.total).mp hp⟩

end FracDenom.Tables
