/-
Joining path decompositions along the two vertices that can occur on both sides.
-/
import FracDenom.AmplifierLine

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
variable {l k w : ℕ}

namespace Line

variable {W : Type}

private theorem within (d : Line G l w) {z : W} (f : V ↪ W) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ l) (hi : z ∈ (d.bag i).map f)
    (ht : z ∈ (d.bag k).map f) : z ∈ (d.bag j).map f := by
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
  exact mem_map.mpr ⟨u,d.along u i j k hij hjk hk hu (mem_map.mp ht |>.elim
    fun v h => f.injective h.2 ▸ h.1),rfl⟩

theorem chain (e : a ≠ b) (d : Line G l w) (hd : d.Ends a b)
    (c : Line H k w) (hc : 0 ∈ c.bag 0 ∧ 1 ∈ c.bag 0) (he : c.Ends x y) :
    ∃ D : Line (graph G e H) (l+1+k) w, D.Ends (link e n x) (link e n y) := by
  let L (i : ℕ) := (d.bag i).map (old V n)
  let R (i : ℕ) := (c.bag i).map (link e n)
  let B (i : ℕ) := if i ≤ l then L i else R (i-(l+1))
  have bl (i) (h : i ≤ l) : B i = L i := ite_eq_left h
  have br (i) (h : l < i) : B i = R (i-(l+1)) := ite_eq_right (by omega)
  have add (i) : B (l+1+i) = R i := by rw [br _ (by omega),Nat.add_sub_cancel_left]
  have left (u v : V) (h : u = v ∨ G.Adj u v) :
      ∃ i ≤ l+1+k, Sum.inl u ∈ B i ∧ Sum.inl v ∈ B i := by
    obtain ⟨i,hi,hu,hv⟩ := d.holds u v h
    refine ⟨i,by omega,?_⟩
    rw [bl i hi]
    exact ⟨mem_map.mpr ⟨_,hu,rfl⟩,mem_map.mpr ⟨_,hv,rfl⟩⟩
  have right (u v : Face n) (h : u = v ∨ H.Adj u v) :
      ∃ i ≤ l+1+k, link e n u ∈ B i ∧ link e n v ∈ B i := by
    obtain ⟨i,hi,hu,hv⟩ := c.holds u v h
    refine ⟨l+1+i,by omega,?_⟩
    rw [add]
    exact ⟨mem_map.mpr ⟨_,hu,rfl⟩,mem_map.mpr ⟨_,hv,rfl⟩⟩
  have meet (z : Plus V n) {i t : ℕ} (hi : z ∈ L i) (ht : z ∈ R t) :
      z ∈ L l ∧ z ∈ R 0 := by
    obtain ⟨u,_,rfl⟩ := mem_map.mp hi
    obtain ⟨v,_,hv⟩ := mem_map.mp ht
    rcases overlap hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem_map.mpr ⟨_,hd.1,rfl⟩,mem_map.mpr ⟨_,hc.1,rfl⟩⟩
    · exact ⟨mem_map.mpr ⟨_,hd.2,rfl⟩,mem_map.mpr ⟨_,hc.2,rfl⟩⟩
  refine ⟨⟨B,?_,?_,?_⟩,?_⟩
  · intro i hi
    by_cases h : i ≤ l
    · rw [bl i h]
      unfold L
      rw [card_map]
      exact d.small _ h
    · rw [br i (by omega)]
      unfold R
      rw [card_map]
      exact c.small _ (by omega)
  · rintro u v (rfl|h)
    · rcases u with u|u
      · exact left _ _ (.inl rfl)
      · exact right (index u) _ (.inl rfl)
    · rcases choices h with ⟨i,j,hij,rfl,rfl⟩|⟨i,j,hij,rfl,rfl⟩
      · exact left _ _ (.inr hij)
      · exact right _ _ (.inr hij)
  · intro z i j t hij hjt ht hi hz
    by_cases h : t ≤ l
    · rw [bl t h] at hz
      rw [bl i (by omega)] at hi
      rw [bl j (by omega)]
      exact d.within _ hij hjt h hi hz
    rw [br t (by omega)] at hz
    by_cases h' : i ≤ l
    · rw [bl i h'] at hi
      obtain ⟨hl,hr⟩ := meet z hi hz
      by_cases hj : j ≤ l
      · rw [bl j hj]
        exact d.within _ hij hj le_rfl hi hl
      · rw [br j (by omega)]
        exact c.within _ (Nat.zero_le _) (by omega) (by omega) hr hz
    rw [br i (by omega)] at hi
    rw [br j (by omega)]
    exact c.within _ (by omega) (by omega) (by omega) hi hz
  · change link e n x ∈ B _ ∧ link e n y ∈ B _
    rw [add]
    exact ⟨mem_map.mpr ⟨_,he.1,rfl⟩,mem_map.mpr ⟨_,he.2,rfl⟩⟩

end Line

end FracDenom.Amplifier
