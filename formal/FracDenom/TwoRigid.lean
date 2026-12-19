/-
Reading off the positions of an interior forced pair. At the
first tight fold it suffices to test the two neighboring counts.
-/
import FracDenom.TwoReal
import FracDenom.Strip

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j : V} {r z : ℕ}

theorem locate (hz : 0 < z) (hl : z < r) (hG : TreewidthLE (G ⊔ SimpleGraph.edge i j) 2)
    (hy : pairCount G i j r (2*r+1) z)
    (lo : ¬ pairCount G i j r (2*r+1) (z-1))
    (hi : ¬ pairCount G i j r (2*r+1) (z+1)) : Arcs G i j r z := by
  obtain ⟨_,hc,h₁,h₂⟩ := (marked (δ := 1) hG).mp hy
  simp only [mul_one] at h₁ h₂
  constructor
  · by_contra hn
    apply lo
    apply (marked (δ := 1) hG).mpr
    refine ⟨by omega,hc,?_,?_⟩
    · intro p m hp
      have := h₁ p hp
      have hm : m ≠ r-z := fun he => hn ⟨p,by omega⟩
      omega
    · intro p m hp
      have := h₂ p hp
      omega
  · by_contra hn
    apply hi
    apply (marked (δ := 1) hG).mpr
    refine ⟨by omega,hc,?_,?_⟩
    · intro p m hp
      have := h₁ p hp
      omega
    · intro p m hp
      have := h₂ p hp
      have hm : m ≠ z := fun he => hn ⟨p,by omega⟩
      omega

def Unique (G : SimpleGraph V) (i j : V) (r z : ℕ) :=
  ∀ w, pairCount G i j r (2*r+1) w → w = z

theorem First.realizes (h : First G r) (hG : TreewidthLE G 2) (i j : V) :
    ∃ w, pairCount G i j r (2*r+1) w := by
  classical
  obtain ⟨U,t,he,⟨c⟩⟩ := (h.test (s := r) (δ := 1) hG).mpr (by simp)
  exact ⟨c.joint i j,U,t,_,c,he,fun _ => rfl⟩

theorem First.arcs (h : First G r) (hz : 0 < z) (hl : z < r)
    (hG : TreewidthLE (G ⊔ SimpleGraph.edge i j) 2) (hu : Unique G i j r z) :
    Arcs G i j r z := by
  obtain ⟨w,hw⟩ := h.realizes (hG.mono le_sup_left) i j
  obtain rfl := hu _ hw
  exact locate hz hl hG hw (fun hy => by have := hu _ hy; omega) (fun hy => by have := hu _ hy; omega)

variable [Fintype V] [DecidableEq V]

def Forces (G : SimpleGraph V) (i j : V) (r z : ℕ) :=
  ∀ f : FracColoring G, f.weight = fracChromaticNumber G → joint f i j = (z:ℝ)/r

theorem First.unique (h : First G r) (hG : TreewidthLE G 2) (hf : Forces G i j r z) :
    Unique G i j r z := by
  rintro w ⟨U,t,d,c,he,hw⟩
  have hr := h.pos
  have hh := hf (c.fractional hr) (by rw [c.fractional_weight,he,h.value hG]; push_cast; rfl)
  rw [joint,c.fractional_event,show c.joint i j = w from hw ()] at hh
  exact_mod_cast (div_left_inj₀ (by positivity : (r:ℝ) ≠ 0)).mp hh

theorem First.rigid (h : First G r) (hz : 0 < z) (hl : z < r)
    (hG : TreewidthLE (G ⊔ SimpleGraph.edge i j) 2) :
    (Forces G i j r z ↔ Unique G i j r z) ∧ (Unique G i j r z ↔ Arcs G i j r z) := by
  have hv : TreewidthLE G 2 := hG.mono le_sup_left
  have h₁ := h.unique (i := i) (j := j) (z := z) hv
  have h₂ := h.arcs hz hl hG
  have h₃ : Arcs G i j r z → Forces G i j r z :=
    fun hh f hf => (hh.force f h.pos hl.le (hf.trans (h.value hv))).2.2
  exact ⟨⟨h₁,h₃ ∘ h₂⟩,⟨h₂,h₁ ∘ h₃⟩⟩

end FracDenom.Two
