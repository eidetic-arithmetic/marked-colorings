/-
In the small excess range, every implication comes from disjoint addition and padding.
-/
import FracDenom.BlocksIndex
import FracDenom.IntegerLineProduct

open Finset SimpleGraph
namespace FracDenom.Blocks


variable {K : Type} [Fintype K] {c d t n : ℕ} {s b : K → ℕ}
variable {V : Type} {G : SimpleGraph V}

omit [Fintype K] in
theorem collect (ho : ∀ i, HasFold G (s i) (c*s i+b i)) (v : K → ℕ) (A : Finset K) :
    HasFold G (∑ i ∈ A, s i * v i) (c*(∑ i ∈ A, s i * v i)+∑ i ∈ A, b i * v i) := by
  classical
  induction A using Finset.induction with
  | empty => simp only [sum_empty]; exact HasFold.zero _ _
  | @insert i A hi ih =>
    have hu : HasFold G (s i * v i) (c*(s i * v i)+b i * v i) := by
      rw [← mul_assoc,← add_mul,mul_comm (s i),mul_comm _ (v i)]
      exact (ho i).mul _
    rw [sum_insert hi,sum_insert hi]
    exact hu.extend ih

theorem Fits.gives (h : Fits s b t d) (ho : ∀ i, HasFold G (s i) (c*s i+b i)) :
    HasFold G t (c*t+d) := by
  obtain ⟨v,hv,he⟩ := h
  have hh := collect ho v univ
  rw [hv] at hh
  exact hh.pad (Nat.add_le_add_left he _)

theorem implication [Nonempty K] (hs : ∀ i, 0 < s i) (h2 : d+2 < c) :
    (∀ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ i, HasFold G (s i) (c*s i+b i)) → HasFold G t (c*t+d)) ↔ Fits s b t d := by
  refine ⟨fun h => ?_,fun h _ _ _ ho => h.gives ho⟩
  obtain ⟨V,j,G,ho,hg⟩ := witness c hs b
  exact hg t d h2 (h _ j G ho)

open IntegerLine Pentagon Palettes
variable {H : Finset (ℕ × ℕ)}

def paid (c : ℕ) (H : Finset (ℕ × ℕ)) (t d : ℕ) :=
  Fits (fun i : H => i.val.1) (fun i => i.val.2 - c*i.val.1) t d

theorem rule [Nonempty H] (h : Bounds c H) (h2 : d+2 < c) :
    Entails H t (c*t+d) ↔ paid c H t d := by
  unfold paid
  rw [← implication (fun i => h.pos _ i.property) h2]
  have he (i : H) : c*i.val.1+(i.val.2-c*i.val.1) = i.val.2 :=
    Nat.add_sub_of_le (h.floor _ i.property)
  simp only [he]
  exact ⟨fun e V j G hg => e V j G fun x hx => hg ⟨x,hx⟩,
    fun e V j G hg => e V j G fun i => hg i.val i.property⟩

theorem product [Nonempty H] (h : Bounds c H) (h2 : d+2 < c) :
    HasFold (graph (layer h)) t (c*t+d) ↔ paid c H t d :=
  (IntegerLine.test h).trans (rule h h2)

end FracDenom.Blocks
