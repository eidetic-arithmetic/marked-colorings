/-
One finite sparse graph, chosen before the alphabet and the
edge constraints. All spanning subgraphs use the same fibers.
-/
import FracDenom.SelectEstimate

open SimpleGraph Finset
namespace FracDenom.Selection
open Girth

variable {V Ω : Type} {r D n p : ℕ} {R : SimpleGraph V}
    {H : SimpleGraph (Point V n)} {C : Conflict V Ω r}

def Projects (R : SimpleGraph V) (C : Conflict V Ω r) (f : Point V n → Finset Ω) :=
  ∃ F : V → Finset Ω, Compatible C R F ∧
    ∀ v, (∑ i, (f (v,i)).card)/n ≤ (F v).card ∧
      (∀ a, (∀ i, a ∈ f (v,i)) → a ∈ F v) ∧ (∀ a ∈ F v, ∃ i, a ∈ f (v,i))

structure Uniform (R : SimpleGraph V) (r : ℕ) (H : SimpleGraph (Point V n)) : Prop where
  positive : 0 < n
  edges : ∀ ⦃a b⦄, H.Adj a b → R.Adj a.1 b.1
  round : ∀ {Ω : Type} [Fintype Ω] {C : Conflict V Ω r} {f : Point V n → Finset Ω},
    Upstairs C H f → Projects R C f

variable [Fintype V]

theorem of_links (h : Links R p H) (hd : DegLE R D) (hn : 0 < n)
    (hm : D*r*(D*r)+D*r+1 ≤ 2*p) : Uniform R r H := by
  classical
  refine ⟨hn,fun _ _ e => h.projects e,?_⟩
  intro Ω i C f he
  obtain ⟨F,hF,hf⟩ := (read C h he).project hd hn hm
  refine ⟨F,hF,fun v => ?_⟩
  obtain ⟨hs,h1,h2⟩ := hf v
  change (∑ c, (fiber f v c).card)/n ≤ _ at hs
  rw [fiber_sum] at hs
  refine ⟨hs,fun a ha => h1 a ?_,?_⟩
  · change (fiber f v a).card = n
    rw [show fiber f v a = univ from eq_univ_iff_forall.mpr fun _ => mem_fiber.mpr (ha _),
      card_univ,Fintype.card_fin]
  intro a ha
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (fiber f v a).card from h2 _ ha)
  exact ⟨j,mem_fiber.mp hj⟩

def parameter (D r : ℕ) := D*r*(D*r)+D*r+2

theorem uniform_host (hd : DegLE R D) (r g : ℕ) :
    ∃ H : SimpleGraph (Point V (copies (parameter D r) D g 1)),
      Uniform R r H ∧ DegLE H (D*limit (parameter D r)) ∧ g ≤ H.egirth ∧
      (Nontrivial V → R.Connected → H.Connected) ∧
      ∀ S ≤ R, Uniform S r (restrict H S) ∧
        DegLE (restrict H S) (D*limit (parameter D r)) ∧ g ≤ (restrict H S).egirth ∧
        (Nontrivial V → S.Connected → (restrict H S).Connected) := by
  have hp : 2 ≤ parameter D r := by unfold parameter; omega
  have hp' : 0 < parameter D r := by omega
  have hn := copies_pos hp' (h := 1) (by decide) D g
  have hm : D*r*(D*r)+D*r+1 ≤ 2*parameter D r := by unfold parameter; omega
  obtain ⟨H,hl,hD,hg,hr⟩ := host hp hd g (h := 1) (by decide)
  refine ⟨H,of_links hl hd hn hm,hD,hg,fun _ => hl.connected hp' hn,fun S e => ?_⟩
  obtain ⟨hs,hb,hw⟩ := hr S e
  exact ⟨of_links hs (DegLE.mono e hd) hn hm,hb,hw,fun _ => hs.connected hp' hn⟩

end FracDenom.Selection
