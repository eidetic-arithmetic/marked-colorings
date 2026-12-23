/-
Close the binary coefficient with a sum comparison. A new input
having the complementary count gives the lower inequality.
The third boundary list remains arbitrary.
-/
import FracDenom.PetalScale

namespace FracDenom.Petal
open Excess Halves Balance

def Lower (d x : ℕ) (eqOnly : Bool) (n : ℕ) :=
  ∃ P, Sketch P n ∧ ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k j},
    Fintype.card Ω = 8*(d*j) → k = 3*(d*j) → ∀ A B C : State Ω k,
    (P.holds false (d*j) A B C → x*j ≤ meet A B) ∧
    (Balance.cmp eqOnly (x*j) (meet A B) → P.holds true (d*j) A B C)

variable {d B j m c x v n t : ℕ} {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k : ℕ}
    {X Y Z : State Ω k}

theorem closing (hb : 0 < B) (h : c*x+B*((B+c)*j) ≤ B*v+c*((B+c)*j))
    (e : x+v ≤ 3*((B+c)*j)) : x ≤ (B+c)*j+B*j := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B+c by omega)
  linarith only [h,Nat.mul_le_mul_left B e]

/-- Place the sum comparison outside the recursive triangle.
First insert H, then Z. The recursive triangle is X,Y,Z. -/
def closed (B c : ℕ) :=
  node (side₁₃ (.low 1) (side₂₃ (.high 1)
    (node (side₂₃ .edge (scale B c)) (side₂₃ (.high 0) idle) idle))) idle idle

theorem closed_rule (hc : c ≤ 2^t) : Sketch (closed (2^t) c) (29+40*t) := by
  refine Scheme.grow ?_ (Scheme.node
    (((Scheme.node ((multiply hc).second (by decide)) (blank.second (by decide))
      blank).second (by decide)).first (by decide)) blank blank)
  omega

omit [Fintype Ω] in
theorem closed_le (hb : 0 < B)
    (hk : k = 3*((B+c)*j)) (h : (closed B c).holds false ((B+c)*j) X Y Z) :
    meet X Y ≤ (B+c)*j+B*j := by
  obtain ⟨H,⟨hx,hy,W,⟨d,he,_⟩,⟨hw,_⟩,_⟩,_⟩ := h
  have hv := upper_sum (A := X) (U := Y) (V := W) (H := H)
    (s := 3*((B+c)*j)) (c := (B+c)*j) (d := 0) d hk (Nat.add_zero _)
    (by rw [meet_comm]; simpa using (show meet Y H ≤ 1*((B+c)*j) from hy))
    (by simpa using (show meet H W ≤ 0*((B+c)*j) from hw))
    (by rw [meet_comm H X]; have := (show 1*((B+c)*j) ≤ meet X H from hx); omega)
  exact closing hb he hv

theorem closed_fill
    (hn : Fintype.card Ω = 8*((B+c)*j)) (hk : k = 3*((B+c)*j))
    (X Y Z : State Ω k) (h : meet X Y = (B+c)*j+B*j) :
    (closed B c).holds true ((B+c)*j) X Y Z := by
  let m := (B+c)*j
  have hb : B*j ≤ m := Nat.mul_le_mul_right j (Nat.le_add_right _ _)
  change meet X Y = m+B*j at h
  obtain ⟨W,d,e⟩ := neighbor hn hk X Y (v := 2*m-B*j) (by change m ≤ _; omega)
    (by change _ ≤ 3*m; omega)
  obtain ⟨H,hy,hw,ha⟩ := upper_fill hn hk (A := X) (V := W) d
    (show m+0 = _ from Nat.add_zero _) (by omega) (Nat.zero_le _)
  change _ = 4*m at ha
  have eq : c*meet X Y+B*m = B*meet X W+c*m := by
    rw [h,e]
    have u : 2*m-B*j+B*j = 2*m := by omega
    have em : m = (B+c)*j := rfl
    linarith only [congrArg (B*·) u,congrArg (B*·) em]
  refine ⟨H,⟨?_,?_,W,⟨d,eq,?_⟩,⟨?_,trivial⟩,trivial⟩,trivial,trivial⟩
  · exact show 1*m = meet X H by rw [meet_comm]; omega
  · exact show meet Y H = 1*m by rw [meet_comm,hy,one_mul]
  · change _ → m ≤ meet X Y ∧ meet X Y ≤ 2*m
    omega
  exact show meet H W = 0*m by rw [hw,zero_mul]

theorem initial (hc : c ≤ 2^t) :
    Lower (2^t+c) (2^t+2*c) true (35+40*t) := by
  let B := 2^t
  have hb : 0 < B := by unfold B; positivity
  have u := cover_rule.node (closed_rule hc).turn blank
  refine ⟨_,u.grow (by omega),?_⟩
  intro Ω _ _ k j hn hk X Y Z
  have e : (B+2*c)*j + ((B+c)*j+B*j) = 3*((B+c)*j) := by ring
  constructor
  · rintro ⟨V,v,g,_⟩
    have h := cover_le hn hk v
    have h' := closed_le hb hk g
    change (B+2*c)*j ≤ _
    change 3*((B+c)*j) ≤ _ at h
    omega
  intro h
  change (B+2*c)*j = meet X Y at h
  have g₁ : (B+c)*j ≤ meet X Y := by rw [← h]; exact Nat.mul_le_mul_right j (by omega)
  have g₂ : meet X Y ≤ 2*((B+c)*j) := by omega
  obtain ⟨V,v,eq⟩ := fill_cover hn hk X Y ⟨g₁,g₂⟩
  change meet X Y + meet X V = 3*((B+c)*j) at eq
  have hu : meet X V = (B+c)*j+B*j := by omega
  exact ⟨V,v,closed_fill hn hk X V Z hu,trivial⟩

end FracDenom.Petal
