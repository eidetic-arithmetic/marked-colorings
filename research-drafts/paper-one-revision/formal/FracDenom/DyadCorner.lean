/-
Two demands spend the entire central list. The opposite lists
are disjoint. The three original vertices witness both equalities.
-/
import FracDenom.DyadLight
import FracDenom.FixedSlice

open SimpleGraph
namespace FracDenom.Dyad
open Halves Seam Excess FixedTrim

variable {W U Ω : Type} {H : SimpleGraph W} {K : SimpleGraph U}
    {f : Fin 3 ↪ W} {g : W ↪ U} {x y k n a b : ℕ}

theorem corner_lower [DecidableEq Ω] (h : Reads Ω k y starter 0 2 H f)
    (p : Reads Ω k x H (f 0) (f 1) K g) (he : x+y = k) (L : Fold K Ω k) :
    L.joint (g (f 0)) (g (f 1)) = x ∧ L.joint (g (f 0)) (g (f 2)) = y := by
  let R := fun i => (⟨L.colors i,L.size i⟩ : State Ω k)
  obtain ⟨hv,hx⟩ := p.lower R (fun _ _ e => L.separate e)
  obtain ⟨hr,hy⟩ := h.lower _ hv
  let F := (R ∘ g) ∘ f
  have hh : apart (F 2) (F 1) := hr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)
  have hc : meet (F 0) (F 2)+meet (F 0) (F 1) ≤ k := room _ _ hh
  change x ≤ meet (F 0) (F 1) at hx
  change y ≤ meet (F 0) (F 2) at hy
  change meet (F 0) (F 1) = x ∧ meet (F 0) (F 2) = y
  omega

theorem corner_fold [Fintype Ω] [DecidableEq Ω] (h : Reads Ω k y starter 0 2 H f)
    (p : Reads Ω k x H (f 0) (f 1) K g) (he : x+y = k)
    (hn : 2*k ≤ Fintype.card Ω) : HasFold K k (Fintype.card Ω) := by
  obtain ⟨Y,Z,hz⟩ := can_meet (k := k) hn (show 0 ≤ k by omega)
  obtain ⟨X,h₁,h₂⟩ := middle (show x ≤ k by omega) (show y ≤ k by omega)
    (by omega : x+y = 0+k) Y Z hz
  have hap : apart Y Z := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
  let T := ![X,Y,Z]
  have ht : Valid starter apart T := by
    intro i j a
    rcases ((edge_adj ..).mp a).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sym _ _ hap
    exact hap
  obtain ⟨R,hR,hr⟩ := h.fill T ht h₂
  obtain ⟨F,hF,_⟩ := p.fill R hR (by rw [hr,hr]; exact (meet_comm X Y).trans h₁)
  exact fold_iff.mpr ⟨_,inferInstance,inferInstance,rfl,F,hF⟩

theorem corner_numbers [Fintype W] [Fintype U] (h : Insert a b y n starter 0 2 H f)
    (p : Insert a b x n H (f 0) (f 1) K g) (he : x+y = 3*a+b) :
    HasFold K (3*a+b) (8*a+3*b) ∧
    Forced K (g (f 0)) (g (f 1)) (8*a+3*b) (3*a+b) x ∧
    Forced K (g (f 0)) (g (f 2)) (8*a+3*b) (3*a+b) y := by
  have h₀ (q) : Fintype.card (Fin ((8*a+3*b)*q)) = 8*(q*a)+3*(q*b) := by
    rw [Fintype.card_fin]; ring
  have h₁ (q) : (3*a+b)*q = 3*(q*a)+q*b := by ring
  have hh (q) (F : Fold K (Fin ((8*a+3*b)*q)) ((3*a+b)*q)) :
      F.joint (g (f 0)) (g (f 1)) = x*q ∧ F.joint (g (f 0)) (g (f 2)) = y*q := by
    rw [mul_comm x q,mul_comm y q]
    exact corner_lower (h.reads _ _ q (h₀ q) (h₁ q)) (p.reads _ _ q (h₀ q) (h₁ q))
      (by rw [← mul_add,he,mul_comm]) F
  refine ⟨?_,fun q _ F => (hh q F).1,fun q _ F => (hh q F).2⟩
  have hp := corner_fold (h.reads _ _ 1 (h₀ 1) (h₁ 1)) (p.reads _ _ 1 (h₀ 1) (h₁ 1))
    (by simp [he]) (by rw [Fintype.card_fin]; omega)
  simpa using hp

theorem map_empty {V : Type} (f : V ↪ W) : (⊥ : SimpleGraph V).map f = ⊥ := by
  ext; simp [map_adj]

theorem map_line {V : Type} (f : V ↪ W) {a b : V} (h : a ≠ b) :
    (edge a b).map f = edge (f a) (f b) := by
  simpa only [bot_sup_eq,map_empty] using map_sup_edge ⊥ f h

theorem corner_layout (h : Preserve starter 0 2 H f) (p : Preserve H (f 0) (f 1) K g) :
    Theta.Survives K ∧ PlanarEmbed.IsPlanar (K ⊔ edge (g (f 0)) (g (f 1))) ∧
    TreewidthLE (K ⊔ edge (g (f 0)) (g (f 1))) 3 := by
  have ht : starter ⊔ edge 0 1 ⊔ edge 0 2 = ⊤ := by
    rw [← complete_three,bot_sup_eq]
    unfold starter
    ac_rfl
  have hw : TreewidthLE (⊤ : SimpleGraph (Fin 3)) 3 := by
    have u : ∀ i j : Fin 3, hits [[0,1,2]] i j := by decide
    exact from_list (r := [0,1,2]) (B := []) (by decide) (by decide) (fun i j _ => u i j)
  have h₀ := h (edge 0 1)
  rw [ht,map_line _ (by decide)] at h₀
  have h₁ := p ⊥
  rw [map_empty,sup_bot_eq,sup_bot_eq] at h₁
  have h₂ := p (edge (f 0) (f 1))
  rw [map_line g (f.injective.ne (by decide)),sup_assoc,sup_idem] at h₂
  exact ⟨h₁.strong (h₀.strong three_survives),
    h₂.plane (h₀.plane ⟨_,three_plane⟩),h₂.width (h₀.width hw)⟩

end FracDenom.Dyad
