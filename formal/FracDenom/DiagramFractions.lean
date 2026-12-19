/-
An exact switch count for arbitrarily many prescribed fractions.
The necessity uses real optimal colorings alone. The realization
also prescribes the multiples and the whole price interval.
-/
import FracDenom.DiagramCapacity

open SimpleGraph
namespace FracDenom.Diagram

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]
    {L u v : ℕ} {G : SimpleGraph V} {a : V} {b : Fin 1 → V}

def point (u v : ℕ) : Data 1 := (v,fun _ => u)
def ray (u v : ℕ) := AddSubmonoid.closure ({point u v} : Set (Data 1))

theorem ray_fg (u v : ℕ) : (ray u v).FG :=
  (AddSubmonoid.fg_iff _).mpr ⟨_,rfl,Set.finite_singleton _⟩

lemma ray_mem (u v : ℕ) (p : Data 1) : p ∈ ray u v ↔ ∃ t : ℕ, t • point u v = p :=
  AddSubmonoid.mem_closure_singleton

lemma ray_box (hu : u ≤ v) (p : Data 1) (h : p ∈ ray u v) (i : Fin 1) :
    p.2 i ≤ p.1 := by
  obtain ⟨t,rfl⟩ := (ray_mem _ _ _).mp h
  simpa [point] using Nat.mul_le_mul_left t hu

lemma ray_live (u : ℕ) (hv : 0 < v) : Live (ray u v) :=
  ⟨_,AddSubmonoid.subset_closure (Set.mem_singleton _),hv⟩

theorem ray_hull (u : ℕ) (hv : 0 < v) :
    convexHull ℝ (slopes (ray u v)) = {fun _ => (u:ℝ)/v} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_singleton _)
    rintro _ ⟨p,hp,hs,rfl⟩
    obtain ⟨t,rfl⟩ := (ray_mem _ _ _).mp hp
    simp [point] at hs
    have ht : t ≠ 0 := by rintro rfl; simp at hs
    apply Set.mem_singleton_iff.mpr
    funext i
    simp [slope,point]
    field_simp
  · exact Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ ⟨point u v,
      AddSubmonoid.subset_closure (Set.mem_singleton _),hv,rfl⟩)

theorem ray_mass (h : Result (ray u v) L G a b) (hv : 0 < v) :
    fracChromaticNumber G = 3 ∧
    ∀ f : FracColoring G, f.weight = 3 → eventMass f.w {a} {b 0} = (u:ℝ)/v := by
  refine ⟨h.live_iff.mp (ray_live _ hv),fun f hf => ?_⟩
  have he : (fun i => eventMass f.w {a} {b i}) ∈ convexHull ℝ (slopes (ray u v)) :=
    h.real ⟨f,hf,fun _ => rfl⟩
  rw [ray_hull _ hv,Set.mem_singleton_iff] at he
  exact congrFun he 0

theorem ray_schedule (h : Result (ray u v) L G a b) (hl : 0 < L) (hv : 0 < v) (s : ℕ) :
    foldPrice G s = if v ∣ s then 3*s else 3*s+1 := by
  classical
  have hh : (∃ z, (s,z) ∈ ray u v) ↔ v ∣ s := by
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨t,ht⟩ := (ray_mem ..).mp hz
      exact ⟨t,by simpa [point,mul_comm] using (congrArg Prod.fst ht).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,(ray_mem ..).mpr ⟨t,Prod.ext (by simp [point,mul_comm]) rfl⟩⟩
  rw [h.price hl (ray_live u hv)]
  simp only [hh]

def Forces (J : Type) [Fintype J] (x : I → ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
    (e : J → V × V) (a b : V) (f : I → Finset J),
    (∀ i, fracChromaticNumber (select G e (f i)) = 3) ∧
      ∀ i (c : FracColoring (select G e (f i))), c.weight = 3 → eventMass c.w {a} {b} = x i

theorem fractions (hl : 0 < L) (p q : I → ℕ) (hp : ∀ i, p i ≤ q i)
    (hq : ∀ i, 0 < q i) (hi : Function.Injective fun i => (p i:ℝ)/q i) :
    (Forces J (fun i => (p i:ℝ)/q i) ↔ Fintype.card I ≤ capacity J) ∧
    (Fintype.card I ≤ capacity J ↔ Programs J L (fun i => ray (p i) (q i))) := by
  have h1 : Forces J (fun i => (p i:ℝ)/q i) → Fintype.card I ≤ capacity J := by
    rintro ⟨U,_,_,H,e,x,y,f,hc,hm⟩
    exact switch_bound _ (select_mono H e) x y 3 _ hi f hc hm
  have h2 : Fintype.card I ≤ capacity J → Programs J L (fun i => ray (p i) (q i)) :=
    fun h => programs hl h (fun i => ray_fg _ _) (fun i => ray_box (hp i))
  have h3 : Programs J L (fun i => ray (p i) (q i)) → Forces J (fun i => (p i:ℝ)/q i) := by
    rintro ⟨M,f,⟨U,_,_,H,e,x,y,r,h⟩,he⟩
    have ht (i) : Result (ray (p i) (q i)) L (select H e (f i)) x y := by
      have hi : M (f i) = ray (p i) (q i) := he i
      rw [← hi]; exact h.setting _
    exact ⟨U,_,_,H,e,x,y 0,f,fun i => (ray_mass (ht i) (hq i)).1,
      fun i => (ray_mass (ht i) (hq i)).2⟩
  exact ⟨⟨h1,h3 ∘ h2⟩,⟨h2,h1 ∘ h3⟩⟩

end FracDenom.Diagram
