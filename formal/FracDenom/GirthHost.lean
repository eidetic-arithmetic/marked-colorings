/-
Uniform size bound for arbitrary base graphs. All spanning
subgraphs use the same links, on precisely the same fibers.
-/
import FracDenom.GirthPair

open Finset SimpleGraph
namespace FracDenom.Girth
variable {P : Type} {n p g D r : ℕ} {R S : SimpleGraph P} {H : SimpleGraph (Point P n)}

def restrict (H : SimpleGraph (Point P n)) (S : SimpleGraph P) :=
  H ⊓ S.comap Prod.fst

theorem Links.restrict (h : Links R p H) (e : S ≤ R) :
    Links S p (Girth.restrict H S) := by
  refine ⟨fun he => he.2,?_⟩
  intro i j he A B ha hb hc
  obtain ⟨a,h₁,b,h₂,hab⟩ := h.hit (e he) A B ha hb hc
  exact ⟨a,h₁,b,h₂,hab,he⟩

variable [Fintype P]

theorem assemble (hp : 2 ≤ p) (hd : DegLE R D)
    (hr : (D*limit p + 1)^g ≤ r) (hn : n = 8*p*r) :
    ∃ H : SimpleGraph (Point P n), Links R p H ∧ Charges R H (limit p) ∧ g ≤ H.egirth := by
  let A : Set (SimpleGraph P) := {S | S ≤ R ∧ ∃ H : SimpleGraph (Point P n),
    Links S p H ∧ Charges S H (limit p) ∧ g ≤ H.egirth}
  have ha : A.Nonempty := by
    refine ⟨⊥,bot_le,⊥,⟨fun he => False.elim he,?_⟩,?_,by simp⟩
    · intro i j e; exact False.elim e
    · intro x; simp [nbr]
  obtain ⟨S,⟨hs,H,hl,hc,hw⟩,hmax⟩ := (Set.toFinite A).exists_maximal ha
  have he : R ≤ S := by
    intro i j e
    by_contra h
    have he : S ⊔ edge i j ≤ R := sup_le hs ((edge_le_iff _).mpr (Or.inr e))
    have hD (J : SimpleGraph (Point Bool n)) (hj : DegLE J (limit p)) :
        DegLE (H ⊔ J.map (both n e.ne)) (D*limit p) :=
      (hc.add e.ne h hj).bound (DegLE.mono he hd)
    obtain ⟨J,hj,hb,hg⟩ := ambient (P := Bool) (by simpa using hp)
      (by omega : 0 < p) ⊤ hr hn H (both n e.ne) hw hD
    have hm : S ⊔ edge i j ∈ A :=
      ⟨he,_,hl.union (hj.install e.ne),hc.add e.ne h hb,hg⟩
    exact h (hmax hm le_sup_left (Or.inr ((edge_adj i j i j).mpr ⟨Or.inl ⟨rfl,rfl⟩,e.ne⟩)))
  exact (le_antisymm hs he) ▸ ⟨H,hl,hc,hw⟩

def copies (p D g h : ℕ) := 8*p*(h*(D*limit p + 1)^g)

theorem copies_pos (hp : 0 < p) {h : ℕ} (hh : 0 < h) (D g : ℕ) : 0 < copies p D g h := by
  unfold copies
  positivity

theorem host (hp : 2 ≤ p) (hd : DegLE R D) (g : ℕ) {h : ℕ} (hh : 0 < h) :
    ∃ H : SimpleGraph (Point P (copies p D g h)),
      Links R p H ∧ DegLE H (D*limit p) ∧ g ≤ H.egirth ∧
      ∀ S ≤ R, Links S p (restrict H S) ∧ DegLE (restrict H S) (D*limit p) ∧
        g ≤ (restrict H S).egirth := by
  obtain ⟨H,hl,hc,hw⟩ := assemble hp hd (g := g) (n := copies p D g h)
    (Nat.le_mul_of_pos_left _ hh) rfl
  exact ⟨H,hl,hc.bound hd,hw,fun S he => ⟨hl.restrict he,
    DegLE.mono inf_le_left (hc.bound hd),hw.trans (egirth_anti inf_le_left)⟩⟩

end FracDenom.Girth
