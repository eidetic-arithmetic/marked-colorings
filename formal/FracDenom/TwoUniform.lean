/-
The exact palette test, with the optional prescription of one
overlap or even the names on both terminals.
-/
import FracDenom.TwoWalk
import FracDenom.FoldPrice

open Finset SimpleGraph
namespace FracDenom.Two

variable {V Ω : Type} [DecidableEq Ω] {G : SimpleGraph V} {i j : V} {s δ z : ℕ}

theorem toSolves (f : Fold G Ω s) (δ : ℕ) :
    Solves (2*s+δ) (fun _ => s) (ordinary G δ) f.colors := by
  refine ⟨f.size,?_⟩
  rintro i j b w ⟨h,rfl,rfl⟩
  have e := distance (f.colors i) (f.colors j)
  rw [disjoint_iff_inter_eq_empty.mp (f.separate h),card_empty,f.size,f.size] at e
  simp [cost]; omega

def makeFold {X : V → Finset Ω} (r : Solves (2*s+δ) (fun _ => s) (ordinary G δ) X) :
    Fold G Ω s where
  colors := X
  size := r.size
  separate i j h := by
    have hh := r.test (i := i) (j := j) (b := true) (w := δ) ⟨h,rfl,rfl⟩
    have e := distance (X i) (X j)
    rw [r.size,r.size] at e
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
    simp [cost] at hh
    omega

theorem unmarked (hG : TreewidthLE G 2) :
    HasFold G s (2*s+δ) ↔ Circuits G s δ := by
  classical
  rw [← circuits]
  constructor
  · rintro ⟨Ω,f,hn,⟨c⟩⟩
    exact (toSolves c δ).consistent hn
  · intro hc
    obtain ⟨X,hX⟩ := (feasible (Fintype.card_fin (2*s+δ)) (fun _ => by omega)
      (ordinary_parity G s δ) hG (ordinary_support G δ)).mpr hc
    exact ⟨_,inferInstance,Fintype.card_fin _,⟨makeFold hX⟩⟩

def WalkBounds (G : SimpleGraph V) (i j : V) (s δ z : ℕ) :=
  z ≤ s ∧ Circuits G s δ ∧
    (∀ (p : G.Walk i j) ⦃r : ℕ⦄, p.length = 2*r → s ≤ z+r*δ) ∧
     ∀ (p : G.Walk i j) ⦃r : ℕ⦄, p.length = 2*r+1 → z ≤ r*δ

noncomputable abbrev lengths (G : SimpleGraph V) (s δ : ℕ) :=
  shortest (2*s+δ) (fun _ => s) (ordinary G δ)

theorem walk_bounds (hz : z ≤ s) :
    WalkBounds G i j s δ z ↔
      Consistent (2*s+δ) (fun _ => s) (ordinary G δ) ∧
        s+s ≤ lengths G s δ i j false + 2*z ∧
        2*s+δ+2*z ≤ s+s + lengths G s δ i j true := by
  rw [circuits]
  constructor
  · rintro ⟨_,hc,he,ho⟩
    have ht (b) : Alternative G s δ i j b (lengths G s δ i j b) :=
      classify (shortest_route _ _ _ _ _ _)
    refine ⟨hc,?_,?_⟩
    · rcases ht false with h|⟨p,hp,hw⟩
      · simp [cap] at h; omega
      simp [sign] at hp
      have hl : p.length = 2*(p.length/2) := by omega
      have := he p hl
      rw [hl,mul_assoc] at hw
      omega
    · rcases ht true with h|⟨p,hp,hw⟩
      · simp [cap] at h; omega
      simp [sign] at hp
      have hl : p.length = 2*(p.length/2)+1 := by omega
      have := ho p hl
      rw [hl,Nat.add_mul,one_mul,mul_assoc] at hw
      omega
  · rintro ⟨hc,h₁,h₂⟩
    unfold lengths at h₁ h₂
    refine ⟨hz,hc,?_,?_⟩
    · intro p r hr
      have h := (trip p s δ).bound
      rw [hr,show sign (2*r) = false by simp [sign],mul_assoc] at h
      omega
    · intro p r hr
      have h := (trip p s δ).bound
      rw [hr,show sign (2*r+1) = true by simp [sign],Nat.add_mul,one_mul,mul_assoc] at h
      omega

theorem marked (hG : TreewidthLE (G ⊔ edge i j) 2) :
    pairCount G i j s (2*s+δ) z ↔ WalkBounds G i j s δ z := by
  have h (Ω : Type) [Fintype Ω] [DecidableEq Ω] (hn : Fintype.card Ω = 2*s+δ) (hz : z ≤ s) :
      (∃ X : V → Finset Ω, Solves (2*s+δ) (fun _ => s) (ordinary G δ) X ∧
          (X i ∩ X j).card = z) ↔ WalkBounds G i j s δ z :=
    (project hn (fun _ => by omega) (ordinary_parity G s δ) hG
      (ordinary_support G δ) z).trans (walk_bounds hz).symm
  constructor
  · rintro ⟨U,f,d,c,hn,he⟩
    have hx : (c.colors i ∩ c.colors j).card = z := he ()
    have hz : z ≤ s := hx ▸ (card_le_card inter_subset_left).trans_eq (c.size i)
    exact (h U hn hz).mp ⟨_,toSolves c _,hx⟩
  · intro hw
    obtain ⟨X,hX,hz⟩ := (h _ (Fintype.card_fin _) hw.1).mpr hw
    exact ⟨_,inferInstance,inferInstance,makeFold hX,Fintype.card_fin _,fun _ => hz⟩

theorem named [Fintype Ω] (hG : TreewidthLE (G ⊔ edge i j) 2)
    (hn : Fintype.card Ω = 2*s+δ) {A B : Finset Ω} (ha : A.card = s) (hb : B.card = s) :
    PairSets G i j s A B ↔ WalkBounds G i j s δ (A ∩ B).card := by
  rw [PairSets.iff ha hb,hn,marked hG]

end FracDenom.Two
