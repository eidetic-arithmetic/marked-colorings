/-
The joint law on all old vertices, including all excess coverage
away from the replaced vertices.
-/
import FracDenom.CanopyLoose
import FracDenom.CanopyPalette

open SimpleGraph Finset
namespace FracDenom.Canopy.Machine

variable {V Ω : Type} [Fintype V] {p k b g s : ℕ} {S : Finset V} {R : SimpleGraph V}
    {B : V → Slot V} {J : Blocks B} (h : Machine R S p k b g B J) (F : SimpleGraph V)

include h

theorem send [Fintype Ω] [DecidableEq Ω] (he : p*s ≤ k*Fintype.card Ω) :
    Carry F (· ∈ S) id (net B J F) (home B) Ω s := by
  intro f ht
  have ex (v : V) : ∃ u : Loose (J v) Ω s, ∀ i, u.sets ((B v).atPort i) = f.sets v := by
    by_cases hv : v ∈ S
    · obtain ⟨u,hu⟩ := (h.good v).fill he (f.sets v) (ht v hv)
      exact ⟨⟨u.colors,fun x => (u.size x).ge,u.separate⟩,hu⟩
    · exact ⟨⟨fun _ => f.sets v,fun _ => f.size v,fun _ _ e =>
        (e.ne ((h.plain v hv).allEq _ _)).elim⟩,fun _ => rfl⟩
  choose u hu using ex
  refine ⟨⟨fun x => (u x.1).sets x.2,fun x => (u x.1).size x.2,?_⟩,
    fun i => (hu i none).symm⟩
  rintro x y (a|⟨v,e⟩)
  · rw [a.2.1,a.2.2,hu,hu]
    exact f.apart a.1
  · obtain ⟨i,j,eij,rfl,rfl⟩ := (map_adj ..).mp e
    exact (u v).apart eij

theorem read [Fintype Ω] [DecidableEq Ω] (hs : 0 < s) (he : p*s = k*Fintype.card Ω) :
    Carry (net B J F) (fun _ => False) (home B) F id Ω s :=
  fun f _ => ⟨⟨f.sets ∘ home B,fun _ => f.size _,keep (h.back F he) hs f⟩,fun _ => rfl⟩

theorem all_laws [DecidableEq V] (hk : 0 < k) (μ : ((V → Bool) → ℝ) → ℝ) :
    (∃ u : FracColoring (net B J F), u.weight = (p:ℝ)/k ∧ fullLaw u (home B) = μ) ↔
    ∃ f : FracColoring F, f.weight = (p:ℝ)/k ∧ (∀ v ∈ S, f.TightAt v) ∧ fullLaw f id = μ := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,he⟩ := real_lift (P := fun _ => False) (a := ⇑(home B)) (d := id)
      hk u hu (fun _ => False.elim) (fun t ht _ => h.read F (Nat.mul_pos hk ht)
        (by rw [Fintype.card_fin]; ring))
    refine ⟨f,hf,fun v hv => ?_,he.symm⟩
    have ht := h.tight u hu (home B v) hv
    have he' := fullLaw_pair he v v
    have := (show eventMass u.w {home B v} {home B v} = 1 by
      simpa [FracColoring.TightAt,eventMass,sum_filter,MeetsBoth,Finset.Nonempty] using ht)
    rw [he'] at this
    simpa [FracColoring.TightAt,eventMass,sum_filter,MeetsBoth,Finset.Nonempty] using this
  · rintro ⟨f,hf,ht,rfl⟩
    obtain ⟨u,hu,he⟩ := real_lift (P := (· ∈ S)) (a := id) (d := ⇑(home B))
      hk f hf ht (fun _ _ _ => h.send F (by rw [Fintype.card_fin]; exact le_of_eq (by ring)))
    exact ⟨u,hu,he.symm⟩

end FracDenom.Canopy.Machine
