/-
One can prescribe the names of all symbols throughout the theorem.
Once the entire histogram has been specified, its realizations
differ only by a permutation on the observed rows.
-/
import FracDenom.FullMachine

open Finset SimpleGraph
namespace FracDenom.Tables
open Rings

variable {M V Ω U : Type} [Fintype M] [Fintype V] [DecidableEq V] [Fintype Ω] [DecidableEq Ω]
    {s n : ℕ} {G : SimpleGraph V} {a : M → V}

def membership (X : M → Finset Ω) (o : Ω) : Word M := fun i => decide (o ∈ X i)

def data (X : M → Finset Ω) := hist (membership X) univ

theorem data_of_fold (f : Fold G Ω s) : observe a f.mult = data (f.colors ∘ a) := by
  funext b
  unfold observe
  rw [f.sum_mult]
  have he (o) : bits a (f.cls o) = membership (f.colors ∘ a) o := by
    funext i; simp [bits,membership]
  simp_rw [he]
  rfl

theorem permute {X : M → Finset Ω} [Fintype U] [DecidableEq U] {Y : M → Finset U}
    (he : data X = data Y) :
    ∃ e : Ω ≃ U, ∀ i, (X i).map e.toEmbedding = Y i := by
  let g (b : Word M) := Fintype.equivOfCardEq
    (show Fintype.card {o // membership X o = b} =
      Fintype.card {o // membership Y o = b} by
        rw [Fintype.card_subtype,Fintype.card_subtype]
        exact congrFun he b)
  let e := Equiv.ofFiberEquiv g
  have hm (o) : membership Y (e o) = membership X o := Equiv.ofFiberEquiv_map g o
  refine ⟨e,fun i => ?_⟩
  ext y
  obtain ⟨o,rfl⟩ := e.surjective y
  have hr := Bool.eq_iff_iff.mp (congrFun (hm o).symm i)
  exact (mem_map' e.toEmbedding).trans (by simpa [membership] using hr)

theorem seen_named (X : M → Finset Ω) :
    Seen G a s (Fintype.card Ω) (data X) ↔ ∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i := by
  constructor
  · rintro ⟨U,j,l,f,_,he⟩
    rw [data_of_fold] at he
    obtain ⟨e,he⟩ := permute he
    exact ⟨f.relabel e,he⟩
  · rintro ⟨f,hf⟩
    have he : f.colors ∘ a = X := funext hf
    exact ⟨_,inferInstance,inferInstance,f,rfl,by rw [data_of_fold,he]⟩

namespace Setting

variable {I J : Type} [Fintype I] [DecidableEq M] {p k L t : ℕ} {D : Family J M}
    {A : ListOf p k D I} {T : Finset J} (e : Setting A T L G a)

include e

theorem prescribed (hn : Fintype.card Ω = p*t) (X : M → Finset Ω) :
    (∃ f : Fold G Ω (k*t), ∀ i, f.colors (a i) = X i) ↔ (t,data X) ∈ D T := by
  rw [← seen_named,hn,e.exact]

theorem multiple (t : ℕ) : HasFold G (k*t) (p*t) ↔ ∃ z, (t,z) ∈ D T := by
  classical
  constructor
  · rintro ⟨U,i,hu,⟨f⟩⟩
    exact ⟨_,(e.exact _ _).mp ⟨_,i,inferInstance,f,hu,rfl⟩⟩
  · rintro ⟨z,hz⟩
    obtain ⟨U,i,_,f,hu,_⟩ := (e.exact _ _).mpr hz
    exact ⟨_,i,hu,⟨f⟩⟩

theorem floor (hk : 0 < k) (hf : HasFold G s n) : p*s ≤ k*n := by
  have h₁ := mul_le_mul_of_nonneg_right e.lower (Nat.cast_nonneg (α := ℝ) s)
  have h₂ := (h₁.trans (foldPrice.lower _ _)).trans (Nat.cast_le.mpr hf.bound)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (n:ℝ)] at h₂
  exact_mod_cast h₂

theorem named (h : Ratio p k) (hs : 0 < s) (hl : s ≤ k*L) (X : M → Finset Ω)
    (hx : ∀ i, (X i).card = s) :
    (∃ f : Fold G Ω s, ∀ i, f.colors (a i) = X i) ↔
      p*s < k*Fintype.card Ω ∨
      ∃ t, s = k*t ∧ Fintype.card Ω = p*t ∧ (t,data X) ∈ D T := by
  constructor
  · rintro ⟨f,hf⟩
    have hfold : HasFold G s (Fintype.card Ω) := ⟨Ω,_,rfl,⟨f⟩⟩
    rcases (e.floor h.den hfold).eq_or_lt with he|he
    · obtain ⟨t,rfl,hn⟩ := Distant.grid_eq h he
      exact Or.inr ⟨t,rfl,hn,(e.prescribed hn X).mp ⟨f,hf⟩⟩
    · exact Or.inl he
  · rintro (he|⟨t,rfl,hn,hz⟩)
    · exact e.spare hs hl he X hx
    · exact (e.prescribed hn X).mpr hz

theorem live (h : Ratio p k) :
    fracChromaticNumber G = (p:ℝ)/k ↔ ∃ t, 0 < t ∧ ∃ z, (t,z) ∈ D T := by
  have hd := h.den
  constructor
  · intro he
    obtain ⟨r,hr,⟨n,hn,hq⟩,_⟩ := small_tight_fold G
    rw [he,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm (n:ℝ)] at hq
    obtain ⟨t,rfl,rfl⟩ := Distant.grid_eq h (s := r) (n := n) (by exact_mod_cast hq.symm)
    exact ⟨t,Nat.pos_of_mul_pos_left hr,(e.multiple t).mp hn⟩
  · rintro ⟨t,ht,hz⟩
    exact le_antisymm ((((e.multiple t).mpr hz).ratio (Nat.mul_pos hd ht)).trans_eq
      (by push_cast; field_simp)) e.lower

end Setting
end FracDenom.Tables
