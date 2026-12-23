/-
A price gap from incompatible laws on an interface. Neither
individual graph needs a gap, and only one needs the extension
property. One extra symbol on the other side suffices.
-/
import FracDenom.FullPaste
import FracDenom.FullForever

open Finset SimpleGraph
namespace FracDenom.Paste
open Tables Rings ColoringTransport

variable {V W M : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype M] {G : SimpleGraph V} {H : SimpleGraph W} {a : M → V} {b : M → W}
    (ha : Function.Injective a) (hb : Function.Injective b)
    [Fintype (Vertex V b)] [DecidableEq (Vertex V b)] {p k L t : ℕ}

def Clash (p k : ℕ) (G : SimpleGraph V) (a : M → V) (H : SimpleGraph W) (b : M → W) :=
  ∀ t, 0 < t → ∀ z, Seen G a (k*t) (p*t) z → Seen H b (k*t) (p*t) z → False

include hb in
theorem rise (h : Ratio p k) (hn : (p:ℝ)/k ≤ fracChromaticNumber H)
    (hc : Clash p k G a H b) (hg : Free G a p k L)
    (ht : 0 < t) (hl : t ≤ L) (hh : HasFold H (k*t) (p*t)) :
    Rise p k t (fracChromaticNumber (graph G H ha b)) := by
  have hk := h.den
  constructor
  · have he : (p:ℝ)/k ≤ fracChromaticNumber (graph G H ha b) := by
      apply le_fracChromaticNumber
      intro f
      let j := two G H ha b
      exact hn.trans ((fracChromaticNumber_le (pullFrac j (fun e => j.map_adj e) f)).trans_eq
        (pullFrac_weight _ _ _))
    apply he.lt_of_ne
    intro eq
    obtain ⟨r,hr,⟨n,⟨Ω,i,hn',⟨f⟩⟩,hq⟩,_⟩ := small_tight_fold (graph G H ha b)
    rw [← eq,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm (n:ℝ)] at hq
    obtain ⟨m,rfl,rfl⟩ := Distant.grid_eq h (s := r) (n := n) (by exact_mod_cast hq.symm)
    classical
    exact (intersect ha hb (G := G) (H := H) (s := k*m) (n := p*m) _).mp
      ⟨_,i,inferInstance,f,hn',rfl⟩ |>.elim (hc m (Nat.pos_of_mul_pos_left hr) _)
  · apply Rings.upper hk ht
    obtain ⟨Ω,i,hu,⟨g⟩⟩ := hh.pad (Nat.le_succ _)
    classical
    have he : p*(k*t) < k*Fintype.card Ω := by
      rw [hu,Nat.mul_succ,mul_left_comm p k]
      omega
    obtain ⟨f,hf⟩ := hg (Nat.mul_pos hk ht) (Nat.mul_le_mul_left k hl) he
      (g.colors ∘ b) (fun _ => g.size _)
    obtain ⟨u,_⟩ := combine ha hb f g hf
    exact ⟨Ω,i,hu,⟨u⟩⟩

end FracDenom.Paste

namespace FracDenom.Tables
open Rings

variable {M V : Type} [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : M → V} {p k t L : ℕ} {z : Record M}

def ray (z : Record M) := AddSubmonoid.closure ({z} : Set (Record M))

omit [Fintype M] [DecidableEq M] in
theorem ray_iff (y z : Record M) : y ∈ ray z ↔ ∃ n : ℕ, n • z = y :=
  AddSubmonoid.mem_closure_singleton

theorem probe (h : Ratio p k) (e : Valid p k z) (hz : 0 < z.1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (b : M → W),
      Function.Injective b ∧ (p:ℝ)/k ≤ fracChromaticNumber H ∧
      HasFold H (k*z.1) (p*z.1) ∧
      ∀ t u, Seen H b (k*t) (p*t) u ↔ (t,u) ∈ ray z := by
  let D : Family Empty M := fun _ => ray z
  have hA : Nonempty (ListOf p k D Unit) := by
    refine ⟨fun _ => z,fun _ => univ,fun _ => hz,fun _ => e,
      fun _ => AddSubmonoid.subset_closure (Set.mem_singleton _),?_⟩
    intro T y
    change y ∈ ray z ↔ _
    rw [ray_iff]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨fun _ => n,fun _ _ => subset_univ _,by simp⟩
    · rintro ⟨n,_,rfl⟩
      exact ⟨n (),by simp⟩
  obtain ⟨A⟩ := hA
  obtain ⟨W,i,j,H,r,b,B⟩ := synthesize h A 1 1 (by decide)
  have he := B.run ∅
  exact ⟨_,i,j,_,b,B.marks,he.lower,(he.multiple _).mpr ⟨z.2,
    AddSubmonoid.subset_closure (Set.mem_singleton z)⟩,he.exact⟩

theorem missed (h : Ratio p k) (e : Valid p k z) (hz : 0 < z.1) :
    ∃ C, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (a : M → V) (L : ℕ), Function.Injective a → Free G a p k L →
      (∀ d : ℕ, 0 < d → d • z ∉ spectrum p k G a) →
      L^2 ≤ (Fintype.card V+C)^(Fintype.card V+C) := by
  classical
  obtain ⟨W,i,j,H,b,hb,hn,ht,hq⟩ := probe h e hz
  refine ⟨Fintype.card W+z.1+2,?_⟩
  intro V r l G a L ha hg hd
  let N := Fintype.card V+(Fintype.card W+z.1+2)
  have hN : 2 ≤ N := by unfold N; omega
  let m := Fintype.card (Paste.Vertex V b)
  have hm : m+2 ≤ N := by
    have hl : m ≤ Fintype.card V + Fintype.card W := Paste.order
    unfold N; omega
  by_cases hL : z.1 ≤ L
  · have hc : Paste.Clash p k G a H b := by
      intro t ht' u hf hw
      obtain ⟨d,he⟩ := (ray_iff _ _).mp ((hq t u).mp hw)
      have hp : 0 < d := by
        by_contra! h0
        have h1 := congrArg Prod.fst he
        simp [show d = 0 by omega] at h1
        omega
      exact hd d hp (he.symm ▸ (spectrum_iff G a (p := p) (k := k) (t,u)).mpr hf)
    let q := L / z.1
    have hp : 0 < q := Nat.div_pos hL hz
    have hd' : HasFold H (k*(q*z.1)) (p*(q*z.1)) := by
      rw [mul_left_comm k q,mul_left_comm p q]
      exact ht.mul q
    have hr := Paste.rise ha hb h hn hc hg (Nat.mul_pos hp hz) (Nat.div_mul_le_self _ _) hd'
    have hdet : (q*z.1)^2 ≤ m^m := hr.bound h.den (Nat.mul_pos hp hz)
    have hq' : L ≤ q*z.1*2 := by
      have hu : L % z.1 + q*z.1 = L := by unfold q; rw [mul_comm]; exact Nat.mod_add_div _ _
      have hv := Nat.mod_lt L hz
      have hw := Nat.le_mul_of_pos_left z.1 hp
      omega
    calc
      L^2 ≤ (q*z.1*2)^2 := Nat.pow_le_pow_left hq' _
      _ ≤ N^(m+2) := by
        rw [mul_pow,pow_add]
        exact Nat.mul_le_mul (hdet.trans (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left hN _)
      _ ≤ N^N := Nat.pow_le_pow_right (by omega) hm
  · have hl : L ≤ N := by unfold N; omega
    exact (Nat.pow_le_pow_left hl _).trans (Nat.pow_le_pow_right (by omega) hN)

end FracDenom.Tables
