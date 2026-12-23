/-
The price envelope for a clique. The linear tests are
sufficient up to a common replication of the palette.
-/
import FracDenom.StretchAdjacent

open SimpleGraph Finset
namespace FracDenom.Stretch.Clique
open Tables

variable {n t k d i : ℕ} {x : ℝ}

def coeff (n i : ℕ) : ℝ := 2*(i:ℝ)*(n-1-i)
def height (n t i : ℕ) : ℝ := n*(((n:ℝ)-1)*(t-1)+2*i)
def Tests (n t : ℕ) (x : ℝ) := ∀ i : ℕ, 0 < i → i+1 < n → coeff n i*x ≤ height n t i

theorem test (n i t : ℕ) {k d x : ℝ} (hd : 0 < d) (he : 2*k+d = x*d) :
    line n i (2*k+d) k ≤ cap n (2*k+d) (t*d) ↔ coeff n i*x ≤ height n t i := by
  nth_rw 2 [← mul_le_mul_iff_left₀ hd]
  unfold line cap coeff height
  have h : 2*(i:ℝ)*(n-1-i)*x*d = 2*i*(n-1-(i:ℝ))*(2*k+d) := by rw [mul_assoc,← he]
  rw [h]
  constructor <;> intro <;> linarith

theorem Tests.all (h : Tests n t x) (ht : Odd t) (hi : i < n) :
    coeff n i*x ≤ height n t i := by
  have he : 1 ≤ (t:ℝ) := by exact_mod_cast ht.pos
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.one_le_of_lt hi)
  have hp : 0 ≤ height n t i := by
    unfold height
    exact mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
  by_cases hz : 0 < i ∧ i+1 < n
  · exact h _ hz.1 hz.2
  rcases show i = 0 ∨ n = i+1 by omega with h'|h'
  · simpa [coeff,h'] using hp
  subst n
  simpa [coeff] using hp

theorem triangle (hn : 3 ≤ n) : Two.Loop (⊤ : SimpleGraph (Fin n)) 1 := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  have hx : (⊤ : SimpleGraph (Fin n)).Adj x y := by simp [x,y]
  have hy : (⊤ : SimpleGraph (Fin n)).Adj y z := by simp [y,z]
  have hz : (⊤ : SimpleGraph (Fin n)).Adj z x := by simp [z,x]
  exact ⟨x,.cons hx (.cons hy (.cons hz .nil)),rfl⟩

noncomputable def price (n t : ℕ) := rho (⊤ : SimpleGraph (Fin n)) t

theorem necessary (hn : 3 ≤ n) (ht : Odd t) :
    Tests n t (price n t) := by
  obtain ⟨d,z,hd,hz,he⟩ := (optimum (triangle hn) ht (Empty.elim : Empty → Fin n)).2
  obtain ⟨w,hw,hc,hu⟩ := (hz.read ht).count
  rw [hu,hw.size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
  intro i _ _
  refine (test n i t (by positivity : (0:ℝ) < d) he).mp ?_
  have hh := (lower hw i).trans (limit hc)
  rwa [Fintype.card_fin,hw.size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul] at hh

theorem sufficient (hn : 3 ≤ n) (ht : Odd t) (hd : 0 < d)
    (he : 2*(k:ℝ)+d = x*d) (h : Tests n t x) : x ≤ price n t := by
  have hn' : 1 < Fintype.card (Fin n) := by simp; omega
  obtain ⟨i,m,w,hi,hm,hs,ha,hw⟩ := adjacent (Fin n) (by omega) k hd
  rw [Fintype.card_fin] at hi
  have he' : 2*((m*k:ℕ):ℝ)+(m*d:ℕ) = x*(m*d:ℕ) := by
    push_cast; linarith [congrArg (fun y : ℝ => m*y) he]
  have hp : 0 < ((m*d:ℕ):ℝ) := by positivity
  have hc : Covers ⊤ (t*(m*d)) w := by
    refine hs.suffices hn' ?_
    rw [ha.exact hw,Fintype.card_fin,hw.size,Nat.cast_add,Nat.cast_mul 2,
      Nat.cast_ofNat,Nat.cast_mul t]
    exact (test n i t hp he').mpr (h.all ht hi)
  let z : Record Empty := (m*k,Tables.observe (Empty.elim : Empty → Fin n) w)
  have hz : Bare ⊤ t (m*d) z := Frame.fill ht (G := (⊤ : SimpleGraph (Fin n))) ⟨w,hw,hc,rfl⟩
  have hh := hz.limit (triangle hn) ht
  rw [hz.2,show z.1 = m*k from rfl,Nat.cast_add,Nat.cast_mul 2,Nat.cast_ofNat,he'] at hh
  exact le_of_mul_le_mul_right hh hp

end FracDenom.Stretch.Clique
