/-
The least price at every fold, including the exact set of tight
folds, for graphs admitting a width two decomposition.
-/
import FracDenom.TwoCycle
import FracDenom.CirclePrice

open Finset SimpleGraph
open FracDenom.CliqueSumOuterplanar
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {x y : V} {s δ r n : ℕ}

theorem edge_lower (hxy : G.Adj x y) (hf : HasFold G s n) : 2*s ≤ n := by
  classical
  obtain ⟨Ω,f,rfl,⟨X⟩⟩ := hf
  have hu := card_le_univ (X.colors x ∪ X.colors y)
  rwa [card_union_of_disjoint (X.separate hxy),X.size,X.size,← two_mul] at hu

theorem First.edge (h : First G r) : ∃ x y, G.Adj x y := by
  obtain ⟨x,p,hp⟩ := h.1
  exact ⟨_,_,p.adj_getVert_succ (i := 0) (by omega)⟩

theorem First.test (h : First G r) (hG : TreewidthLE G 2) :
    HasFold G s (2*s+δ) ↔ s ≤ r*δ := by
  rw [unmarked hG]
  constructor
  · intro hc
    obtain ⟨x,p,hp⟩ := h.1
    exact hc p hp
  · intro hl x p m hp
    exact hl.trans (Nat.mul_le_mul_right _ (h.2 _ ⟨x,p,hp⟩))

theorem First.price (h : First G r) (hG : TreewidthLE G 2) (s : ℕ) :
    LeastFold G s (2*s+Rings.roundUp 1 r s) := by
  have hu (δ : ℕ) : HasFold G s (2*s+δ) ↔ Rings.roundUp 1 r s ≤ δ := by
    rw [h.test hG,Rings.rounded h.pos,one_mul]
  refine ⟨(hu _).mpr le_rfl,?_⟩
  intro n hn
  obtain ⟨x,y,hxy⟩ := h.edge
  have := edge_lower hxy hn
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_add_of_le this
  exact Nat.add_le_add_left ((hu δ).mp hn) _

theorem even_price (h : ∀ m, ¬ Loop G m) (hG : TreewidthLE G 2) (hxy : G.Adj x y) (s : ℕ) :
    LeastFold G s (2*s) := by
  refine ⟨?_,fun _ => edge_lower hxy⟩
  have hh : Circuits G s 0 := fun x p m hp => (h m ⟨x,p,hp⟩).elim
  simpa using (unmarked hG).mpr hh

variable [Fintype V] [DecidableEq V]

theorem First.value (h : First G r) (hG : TreewidthLE G 2) :
    fracChromaticNumber G = (2*r+1 : ℝ)/r := by
  have hh : HasFold G r (2*r+1) := (h.test hG).mpr (by simp)
  exact le_antisymm (by simpa using hh.ratio h.pos) (lower_of_polygon h.pos h.polygon)

theorem even_value (h : ∀ m, ¬ Loop G m) (hG : TreewidthLE G 2) (hxy : G.Adj x y) :
    fracChromaticNumber G = 2 := by
  refine le_antisymm (by simpa using (even_price h hG hxy 1).1.ratio (by decide)) ?_
  obtain ⟨t,ht,⟨n,hn,he⟩,_⟩ := small_tight_fold G
  have hl : (2:ℝ)*t ≤ n := by exact_mod_cast edge_lower hxy hn
  rw [he] at hl
  exact le_of_mul_le_mul_right hl (by exact_mod_cast ht)

theorem First.tight (h : First G r) (hG : TreewidthLE G 2) :
    TightFold G s ↔ r ∣ s := by
  have hr := h.pos
  have hp : 0 < (r : ℝ) := by exact_mod_cast hr
  constructor
  · rintro ⟨n,hn,he⟩
    obtain ⟨x,y,hxy⟩ := h.edge
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (edge_lower hxy hn)
    rw [h.value hG] at he
    push_cast at he
    field_simp at he
    have he' : (s : ℝ) = r*d := by linarith
    exact ⟨d,by exact_mod_cast he'⟩
  · rintro ⟨d,rfl⟩
    refine ⟨_,(h.test (s := r*d) (δ := d) hG).mpr le_rfl,?_⟩
    rw [h.value hG]
    push_cast
    field_simp

theorem First.firstFold (h : First G r) (hG : TreewidthLE G 2) : FirstFold G r :=
  ⟨h.pos,(h.tight hG).mpr (dvd_refl _),fun _ hs ht => Nat.le_of_dvd hs ((h.tight hG).mp ht)⟩

end FracDenom.Two
