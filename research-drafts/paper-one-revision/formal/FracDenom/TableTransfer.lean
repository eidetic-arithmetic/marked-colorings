/-
Conversion of the whole real overlap interval to a planar graph
of width three, with a size linear in the input order at fixed width.
The initial graph need not have price eight thirds.
-/
import FracDenom.TableFinite
import FracDenom.PetalWindow

open SimpleGraph
namespace FracDenom.Tree
open Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t N : ℕ} {a b : V}

theorem limit_pow (t N : ℕ) : limit t N ≤ 2^(3*2^t*N) := by
  let m := 2^t
  have h : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have g := Nat.pow_le_pow_left h N
  unfold limit
  refine (Nat.mul_le_mul_left ((2^m)^(2*(N-1))) g).trans ?_
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 3*2^t*N = m*(3*N) by unfold m; ring]
  exact Nat.mul_le_mul_left _ (by omega)

def InUnit (G : SimpleGraph V) (a b : V) :=
  ∀ f : FracColoring G, f.weight = fracChromaticNumber G → eventMass f.w {a} {b} ≤ 1

theorem joint_ends {L : ℕ} (u : InUnit G a b)
    (c : ∀ z, End G a b z → ∃ q, 0 < q ∧ q^2 ≤ L ∧ ∃ p : ℕ, (q:ℝ)*z = p) :
    ∃ d x y : ℕ, 0 < d ∧ d ≤ L ∧ x ≤ y ∧ y ≤ d ∧
      ∀ z, Mass G a b (fracChromaticNumber G) z ↔ (x:ℝ)/d ≤ z ∧ z ≤ (y:ℝ)/d := by
  obtain ⟨l,v,hl,hv,he,hm⟩ := pair_range (treewidthLE_card (G ⊔ edge a b))
  obtain ⟨p,hp,hp',x,hx⟩ := c _ hl
  obtain ⟨q,hq,hq',y,hy⟩ := c _ hv
  have hd : p*q ≤ L := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,sq L]
    exact Nat.mul_le_mul hp' hq'
  have h₁ : ((x*q:ℕ):ℝ)/(p*q:ℕ) = l := by
    push_cast; rw [← hx]; field_simp
  have h₂ : ((y*p:ℕ):ℝ)/(p*q:ℕ) = v := by
    push_cast; rw [← hy]; field_simp
  have h₃ : v ≤ 1 := by
    obtain ⟨f,hf,ef⟩ := hv.1
    exact ef ▸ u f hf
  have h₄ : (0:ℝ) < (p*q:ℕ) := by positivity
  refine ⟨p*q,x*q,y*p,by positivity,hd,?_,?_,fun z => by rw [hm,h₁,h₂]⟩
  · rw [← h₁,← h₂,div_le_div_iff_of_pos_right h₄] at he
    exact_mod_cast he
  rw [← h₂,div_le_iff₀ h₄,one_mul] at h₃
  exact_mod_cast h₃

theorem common_ends (h : TreewidthLE (G ⊔ edge a b) t) (u : InUnit G a b) :
    ∃ d x y : ℕ, 0 < d ∧ d ≤ limit t (Fintype.card V) ∧ x ≤ y ∧ y ≤ d ∧
      ∀ z, Mass G a b (fracChromaticNumber G) z ↔ (x:ℝ)/d ≤ z ∧ z ≤ (y:ℝ)/d :=
  joint_ends u (fun _ e => e.cleared h)

theorem transfer (h : TreewidthLE G t) (u : InUnit G a b)
    (hn : 56238 + 336000*2^(t+1)*Fintype.card V ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (i j : Fin N) (d x y : ℕ),
      Realizes H i j (3*d) (3*x) (3*y) ∧
      ∀ z, Mass H i j (8/3) z ↔ Mass G a b (fracChromaticNumber G) z := by
  obtain ⟨d,x,y,hd,hb,hx,hy,he⟩ := common_ends (h.sup_edge a b) u
  have ht := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hb.trans (limit_pow _ _))
  have hh : 56238+112000*Nat.clog 2 d ≤ N := by
    rw [show 336000*2^(t+1)*Fintype.card V = 112000*(3*2^(t+1)*Fintype.card V)
      by ring] at hn
    omega
  obtain ⟨H,i,j,r,g⟩ := Petal.rational hd hx hy hh
  exact ⟨H,i,j,d,x,y,r,fun z => (g z).trans (he z).symm⟩

end FracDenom.Tree
