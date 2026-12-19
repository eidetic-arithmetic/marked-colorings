/-
A prescribed interval of folds where one additional symbol allows the
entire box of marked counts. The exact real face and all integral trial
lists are retained at the minimum ratio.
-/
import FracDenom.WordTransfer
import FracDenom.RoundPolytope
import FracDenom.ForcingScale

open Finset SimpleGraph
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 10000
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

namespace FracDenom
variable {U I J : Type} {G : SimpleGraph U} {a : U} {b : I → U} {s n L : ℕ}

/-- Independent arbitrary readings on a prescribed initial interval. -/
def OpenBox (G : SimpleGraph U) (a : U) (b : I → U) (L : ℕ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ L → ∀ z : I → ℕ, (∀ i, z i ≤ s) → Occurs G a b s (3*s+1) z

lemma Occurs.restrict {z : I → ℕ} (h : Occurs G a b s n z) (v : J → I) :
    Occurs G a (b ∘ v) s n (z ∘ v) := by
  obtain ⟨Ω,j,k,f,hΩ,hf⟩ := h
  exact ⟨Ω,j,k,f,hΩ,fun i => hf (v i)⟩

lemma OpenBox.restrict (h : OpenBox G a b L) {v : J → I} (hv : Function.Injective v) :
    OpenBox G a (b ∘ v) L := by
  classical
  intro s hs hL z hz
  let f := Function.extend v z (fun _ => 0)
  have hb (i) : f i ≤ s := by
    by_cases he : ∃ j, v j = i
    · obtain ⟨j,rfl⟩ := he
      rw [show f (v j) = z j from hv.extend_apply _ _ _]; exact hz j
    · simp [f,Function.extend_apply' _ _ _ he]
  exact (show f ∘ v = z from funext fun j => hv.extend_apply z (fun _ => 0) j) ▸ (h s hs hL f hb).restrict v

lemma Occurs.minimum {z : I → ℕ} (h : Occurs G a b s (3*s+1) z) (ht : TriangleAt G a)
    {P : Prop} [Decidable P] (he : Occurs G a b s (3*s) z ↔ P) :
    LeastPalette G a b s z (if P then 3*s else 3*s+1) := by
  split
  · exact ⟨he.mpr ‹P›,fun _ hc => hc.lower ht⟩
  · refine ⟨h,fun k hk => ?_⟩
    have hl := hk.lower ht
    have hn : k ≠ 3*s := fun e => ‹¬P› (he.mp (e ▸ hk))
    omega

namespace Direct
open Sectors Base3
variable {W C E Ω : Type} (Y : Sys W C E)

/-- The whole real image of a trial system. -/
def Image (x : W → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → W → Bool),
    Y.Meets p σ ∧ ∀ w, mass p σ w = x w

/-- Exact count data, without taking a convex hull or saturation. -/
def Attains (s : ℕ) (z : W → ℕ) : Prop :=
  ∃ σ : Fin s → W → Bool, Batch Y σ ∧ ∀ w, freq σ w = z w

structure Horizon (L : ℕ) [Fintype U] [DecidableEq U] (G : SimpleGraph U)
    (a : U) (b : W → U) : Prop where
  chi : fracChromaticNumber G = 3
  degree : DegLE G 4
  connected : G.Connected
  triangles : ∀ v, TriangleAt G v
  left : (G.neighborSet a).ncard = 2
  right : ∀ w, (G.neighborSet (b w)).ncard = 2
  joined : ∀ w, DegLE (G ⊔ edge a (b w)) 4
  ports : Ports G a b
  real : ∀ x, (∃ f : FracColoring G, f.weight = 3 ∧
    ∀ w, eventMass f.w {a} {b w} = x w) ↔ Image Y x
  tight : ∀ s, 1 ≤ s → ∀ z, Occurs G a b s (3*s) z ↔ Attains Y s z
  box : OpenBox G a b L
  distribution : ∀ (A : Type) (_ : Fintype A) (p : A → ℝ) (σ : A → W → Bool),
    (∀ i, 0 ≤ p i) → ((∃ f : FracColoring G, f.weight = 3 ∧
      anchorLaw f a b = law p σ) ↔ Y.Meets p σ)
  word : ∀ s, 1 ≤ s → ∀ σ : Fin s → W → Bool, WordOccurs G a b σ (3*s) ↔ Batch Y σ
  openWord : ∀ s, 1 ≤ s → s ≤ L → ∀ σ : Fin s → W → Bool, WordOccurs G a b σ (3*s+1)

open Classical in
theorem Horizon.minimum [Fintype U] [DecidableEq U] {b : W → U} {Y : Sys W C E}
    (h : Horizon Y L G a b) (hs : 1 ≤ s) (hl : s ≤ L) (z : W → ℕ) (hz : ∀ w, z w ≤ s) :
    LeastPalette G a b s z (if Attains Y s z then 3*s else 3*s+1) :=
  (h.box s hs hl z hz).minimum h.ports.left (h.tight s hs z)

variable [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]

lemma graph4_ports {v : I → W} (hv : Function.Injective v) :
    Ports (graph4 Y) (a4 Y) (fun i => b4 Y (v i)) := by
  apply PortChain.ports (graph Y) alpha (fun i => beta (v i)) (has_neighbor _)
  · intro i j he
    apply hv; simpa [beta,Sectors.row] using he
  · intro i; simp [alpha,beta]

namespace Conditional
variable {V D F : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F] {Z : Sys V D F} {u v : V}

theorem horizon (h : Control Z u v L) {x₀ : W → ℝ} (hne : Image Y x₀) :
    Horizon Y L (graph4 (guarded Y Z u v)) (a4 (guarded Y Z u v))
      (fun w => b4 (guarded Y Z u v) (display w)) := by
  let T := guarded Y Z u v
  obtain ⟨A,_,p,σ,hm,-⟩ := hne
  obtain ⟨τ,hτ,-⟩ := extend Y h hm
  obtain ⟨hd,ha,hb⟩ := graph4_degrees T
  have hp : Ports (graph4 T) (a4 T) (fun w : W => b4 T (display w)) :=
    graph4_ports T display_injective
  have hex : ∃ o, p o ≠ 0 := by
    by_contra! hn
    have := hm.total
    simp [hn] at this
  obtain ⟨o,ho⟩ := hex
  refine ⟨graph4_chi T hτ,hd,graph4_connected T,graph4_triangles T,ha,
    fun w => (hb _).2.1,fun w => ?_,hp,fun x => ?_,fun s hs z => ?_,?_,?_,?_,?_⟩
  · rw [← PortChain.singleton_join_eq]; exact (hb _).2.2
  · constructor
    · rintro ⟨f,hf,hx⟩
      obtain ⟨Ω,j,μ,ρ,hρ,he⟩ := (transfer_real4 T
        (fun i => eventMass f.w {a4 T} {b4 T i})).mp ⟨f,hf,fun i => rfl⟩
      exact ⟨Ω,j,μ,_,project Y h hρ,fun w => (he _).trans (hx w)⟩
    · rintro ⟨Ω,j,μ,ρ,hρ,he⟩
      obtain ⟨ξ,hξ,hr⟩ := extend Y h hρ
      obtain ⟨f,hf,hx⟩ := (transfer_real4 T (mass μ ξ)).mpr ⟨Ω,j,μ,ξ,hξ,fun _ => rfl⟩
      refine ⟨f,hf,fun w => (hx _).trans ?_⟩
      simpa only [mass,hr] using he w
  · constructor
    · intro ho
      obtain ⟨l,hl⟩ := ho.toInt
      obtain ⟨ρ,hok,hc,he⟩ := (transfer_int4_iff T hs
        (fun i => intEvent l.w {a4 T} {b4 T i})).mp ⟨l,fun i => rfl⟩
      have hr : Batch T ρ := ⟨hok,fun e => by unfold freq; rw [he,he,hc]⟩
      exact ⟨_,project_batch Y h hr hs,fun w => (he _).trans (hl w)⟩
    · rintro ⟨ρ,hρ,he⟩
      obtain ⟨ξ,hξ,hr⟩ := extend_batch Y h hρ hs
      obtain ⟨l,hl⟩ := transfer_int4 T ξ hξ.1 hξ.2
      exact Occurs.ofInt hp.left hp.right l (fun w => (hl _).trans ((hr w).trans (he w)))
  · exact fun _ hs hl z hz => box Y h (hm.ok o ho) hs hl z hz
  · exact fun _ _ _ _ => guarded_law Y h
  · exact fun _ => guarded_word Y h
  · exact fun _ hs hl => word_box Y h (hm.ok o ho) hs hl


theorem card (Z : Sys V D F) (u v : V) :
    Fintype.card (PortChain.Vertex (graph (guarded Y Z u v))) ≤
      410 + 1390 * Fintype.card W + 99 * Fintype.card C + 33 * Fintype.card (Tab V D F × Fin 3) := by
  refine (card_chain_le _).trans ?_
  simp only [Tab,Wire,Bit,Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_unit]
  omega

end Conditional

open WalshCircuit.DigitBank
open WalshCircuit.FreeDigits in
theorem horizon_at {x₀ : W → ℝ} (hne : Image Y x₀)
    (h : ℕ) (hr : 4 ≤ r h) (hL : L < (r h)^(r h)) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U) (b : W → U),
      Horizon Y L G a b ∧ Fintype.card U ≤
        410 + 1390 * Fintype.card W + 99 * Fintype.card C + 1188000 * r h := by
  classical
  let : DecidableEq (WalshCircuit.FreeDigits.W h) := Classical.decEq _
  let : DecidableEq (WalshCircuit.FreeDigits.C h) := Classical.decEq _
  let : DecidableEq (WalshCircuit.FreeDigits.E h) := Classical.decEq _
  have hZ := control h hr hL
  refine ⟨_,_,_,_,_,_,Conditional.horizon Y hZ hne,(Conditional.card Y _ _ _).trans ?_⟩
  have hn := WalshCircuit.FreeDigits.count h
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left 33 hn).trans (by omega)

theorem radix_for (L : ℕ) :
    ∃ h, 4 ≤ r h ∧ L < (r h)^(r h) ∧ (r h : ℝ) ≤ 12 * forcingSize L := by
  by_cases h : 4 ≤ L
  · obtain ⟨k,hk,-,hl,hb⟩ := exists_radix L h
    exact ⟨k,hk,hl,hb⟩
  · refine ⟨2,by decide,by norm_num [r]; omega,?_⟩
    norm_num [r]; linarith [forcingSize_ge_one L]

/-- A prescribed initial interval costs only logarithmic order divided
by a double logarithm, independently of the number of comparisons. -/
theorem horizon {x₀ : W → ℝ} (hne : Image Y x₀) (L : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (G : SimpleGraph U) (a : U) (b : W → U),
      Horizon Y L G a b ∧ (Fintype.card U : ℝ) ≤
        410 + 1390 * Fintype.card W + 99 * Fintype.card C + 14256000 * forcingSize L := by
  obtain ⟨h,hr,hL,hb⟩ := radix_for L
  obtain ⟨U,j,k,G,a,b,hG,hN⟩ := horizon_at Y hne h hr hL
  refine ⟨U,j,k,G,a,b,hG,?_⟩
  have hh : (Fintype.card U : ℝ) ≤ 410 + 1390 * Fintype.card W + 99 * Fintype.card C +
      1188000 * (r h : ℝ) := by exact_mod_cast hN
  linarith

end Direct
end FracDenom
