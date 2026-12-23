/-
The endpoint obstruction holds for every overlap, with no
tightness assumption on the two marks. Every extremal coordinate
is the corresponding count of one bounded integral cover.
-/
import FracDenom.TableClique

open SimpleGraph Finset
namespace FracDenom.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t p q : ℕ} {a b : V} {z : ℝ}

def pair (a b : V) (_ : Unit) := MeetsBoth ({a} : Finset V) {b}

omit [Fintype V] in
theorem pair_local (G : SimpleGraph V) (a b : V) : Local (G ⊔ edge a b) (pair a b) := by
  intro _
  refine ⟨{a,b},?_,?_⟩
  · intro i hi j hj e
    right
    rw [edge_adj]
    simp only [mem_insert,mem_singleton] at hi hj
    grind
  exact fun S => by simp [pair,MeetsBoth,Finset.Nonempty]

theorem pair_eq (a b : V) (f : FracColoring G) (u : Unit) :
    events (pair a b) f u = eventMass f.w {a} {b} := by
  classical
  unfold events eventMass
  congr 1
  ext S
  rw [mem_filter,mem_filter]
  rfl

def End (G : SimpleGraph V) (a b : V) (z : ℝ) :=
  (∃ f : FracColoring G, f.weight = fracChromaticNumber G ∧ eventMass f.w {a} {b} = z) ∧
  ((∀ f : FracColoring G, f.weight = fracChromaticNumber G → z ≤ eventMass f.w {a} {b}) ∨
   (∀ f : FracColoring G, f.weight = fracChromaticNumber G → eventMass f.w {a} {b} ≤ z))

theorem End.extreme (h : End G a b z) :
    (fun _ : Unit => z) ∈ (image G (pair a b)).extremePoints ℝ := by
  obtain ⟨⟨f,hf,he⟩,h⟩ := h
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨f,hf,funext fun i => (pair_eq a b f i).trans he⟩,?_⟩
  rintro _ ⟨g,hg,rfl⟩ _ ⟨l,hl,rfl⟩ ⟨u,v,hu,hv,e,w⟩
  funext i
  have hw := congrFun w i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pair_eq] at hw
  rw [pair_eq]
  have hz : u*z + v*z = z := by rw [← add_mul,e,one_mul]
  rcases h with h|h
  · have ht := mul_le_mul_of_nonneg_left (h l hl) hv.le
    exact le_antisymm (le_of_mul_le_mul_left (by linarith only [ht,hz,hw]) hu) (h g hg)
  have ht := mul_le_mul_of_nonneg_left (h l hl) hv.le
  exact le_antisymm (h g hg) (le_of_mul_le_mul_left (by linarith only [ht,hz,hw]) hu)

theorem End.cleared (h : End G a b z) (ht : TreewidthLE (G ⊔ edge a b) t) :
    ∃ q, 0 < q ∧ q^2 ≤ limit t (Fintype.card V) ∧ ∃ p : ℕ, (q:ℝ)*z = p := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨f,hf,he⟩ := Tree.extreme ht le_sup_left (pair_local G a b) h.extreme
  obtain ⟨q,hq,hb,hc⟩ := hf.clears (pair a b)
  rw [he] at hc
  exact ⟨q,hq,hb,hc ()⟩

theorem End.denominator (h : End G a b ((p:ℝ)/q)) (ht : TreewidthLE (G ⊔ edge a b) t)
    (hq : 0 < q) (hr : Nat.Coprime p q) :
    q^2 ≤ limit t (Fintype.card V) := by
  obtain ⟨k,hk,hb,m,hm⟩ := h.cleared ht
  rw [← mul_div_assoc,div_eq_iff (by positivity),mul_comm (k:ℝ)] at hm
  have e : p*k = m*q := by exact_mod_cast hm
  have hd : q ∣ k := hr.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left ..)
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hk hd) _).trans hb

theorem End.lower (h : End G a b ((p:ℝ)/q)) (ht : TreewidthLE G t)
    (hq : 0 < q) (hr : Nat.Coprime p q) :
    Real.log q ≤ treewidthConstantSharp (t+1) * Fintype.card V :=
  (Real.log_le_iff_le_exp (by positivity)).mpr
    (le_exp_of_sq_sharp (h.denominator (ht.sup_edge a b) hq hr))

end FracDenom.Tree
