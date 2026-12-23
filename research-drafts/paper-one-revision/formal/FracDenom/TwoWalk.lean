/-
For uniform demands and disjointness, the only routes that improve
the universal bounds are graph walks of the indicated parity.
-/
import FracDenom.TwoMeet

open Finset SimpleGraph
namespace FracDenom.Two

variable {V : Type} {G : SimpleGraph V} {i j k : V} {s δ w u v : ℕ} {b c : Bool}

def ordinary (G : SimpleGraph V) (δ : ℕ) : Tests V :=
  fun i j b w => G.Adj i j ∧ b = true ∧ w = δ

abbrev Trip (G : SimpleGraph V) (s δ : ℕ) :=
  Route (2*s+δ) (fun _ => s) (ordinary G δ)

theorem ordinary_parity (G : SimpleGraph V) (s δ : ℕ) :
    Parity (2*s+δ) (fun _ => s) (ordinary G δ) := by
  rintro i j b w ⟨_,rfl,rfl⟩
  simp; omega

theorem ordinary_support (G : SimpleGraph V) (δ : ℕ) : Supported (ordinary G δ) G :=
  fun _ _ _ _ e => .inl e.1

def sign (n : ℕ) : Bool := decide (n%2=1)

theorem sign_add (x y : ℕ) : sign (x+y) = (sign x ^^ sign y) := by
  unfold sign
  by_cases h : x%2=1 <;> by_cases h' : y%2=1 <;> simp [h,h'] <;> omega

theorem trip (p : G.Walk i j) (s δ : ℕ) : Trip G s δ i j (sign p.length) (p.length*δ) := by
  induction p with
  | nil => rw [Walk.length_nil,Nat.zero_mul]; exact .stay _
  | @cons i k j hik p ih =>
    rw [Walk.length_cons,add_comm,sign_add,Nat.add_mul,one_mul]
    exact .join (.test ⟨hik,rfl,rfl⟩) ih

def cap (s δ : ℕ) (b : Bool) := if b then 2*s+δ else 2*s

def ByWalk (G : SimpleGraph V) (δ : ℕ) (i j : V) (b : Bool) (w : ℕ) :=
  ∃ p : G.Walk i j, sign p.length = b ∧ p.length*δ = w

theorem ByWalk.pos (h : ByWalk G δ i j true w) : δ ≤ w := by
  obtain ⟨p,hp,rfl⟩ := h
  simp [sign] at hp
  exact Nat.le_mul_of_pos_left _ (by omega)

def Alternative (G : SimpleGraph V) (s δ : ℕ) (i j : V) (b : Bool) (w : ℕ) :=
  cap s δ b ≤ w ∨ ByWalk G δ i j b w

theorem Alternative.pos (h : Alternative G s δ i j true w) : δ ≤ w := by
  rcases h with h|h
  · simp [cap] at h; omega
  · exact h.pos

theorem Alternative.combine (h : Alternative G s δ i j b u) (g : Alternative G s δ j k c v) :
    Alternative G s δ i k (b ^^ c) (u+v) := by
  have hu : b = true → δ ≤ u := fun hb => Alternative.pos (hb ▸ h)
  have hv : c = true → δ ≤ v := fun hc => Alternative.pos (hc ▸ g)
  rcases h with h|⟨p,hp,rfl⟩
  · left
    cases b <;> cases c <;> simp [cap] at h hu hv ⊢ <;> omega
  rcases g with g|⟨q,hq,rfl⟩
  · left
    cases b <;> cases c <;> simp [cap] at g hu hv ⊢ <;> omega
  · right
    exact ⟨p.append q,by rw [Walk.length_append,sign_add,hp,hq],by rw [Walk.length_append,Nat.add_mul]⟩

theorem classify (p : Trip G s δ i j b w) : Alternative G s δ i j b w := by
  induction p with
  | stay i => exact .inr ⟨Walk.nil,rfl,by simp⟩
  | small => left; simp [cap]; omega
  | large => left; simp [cap]; omega
  | gap => left; simp [cap]
  | test h =>
    obtain ⟨he,rfl,rfl⟩ := h
    exact .inr ⟨Walk.cons he Walk.nil,rfl,by simp⟩
  | flip _ ih =>
    rcases ih with h|⟨p,hp,he⟩
    · exact .inl h
    · exact .inr ⟨p.reverse,by simpa using hp,by simpa using he⟩
  | join _ _ h g => exact h.combine g

def Circuits (G : SimpleGraph V) (s δ : ℕ) :=
  ∀ ⦃x : V⦄ (p : G.Walk x x) ⦃r : ℕ⦄, p.length = 2*r+1 → s ≤ r*δ

theorem circuits :
    Consistent (2*s+δ) (fun _ => s) (ordinary G δ) ↔ Circuits G s δ := by
  constructor
  · intro hc x p r he
    have h := trip p s δ
    rw [he,show sign (2*r+1) = true by simp [sign],Nat.add_mul,one_mul,mul_assoc] at h
    have := hc h
    omega
  · intro hc x w hw
    rcases classify hw with h|⟨p,hp,rfl⟩
    · exact h
    · simp [sign] at hp
      have he : p.length = 2*(p.length/2)+1 := by omega
      have := hc p he
      rw [he,Nat.add_mul,one_mul,mul_assoc]
      omega

end FracDenom.Two
