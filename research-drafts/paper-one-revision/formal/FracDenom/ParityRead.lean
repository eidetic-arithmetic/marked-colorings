/-
Read a single name in both old terminals. Across a fixed
edge exactly one list contains that name. At zero or full
overlap this determines its next state.
-/
import FracDenom.ParityPath

open SimpleGraph Finset
namespace FracDenom.Parity

variable {V Ω : Type} {j s n : ℕ} {G : SimpleGraph V} {x y : V}
    {S T : AddSubmonoid ℕ} {z : Fin j → ℕ} {D g : ℕ}

def Shows (G : SimpleGraph V) (e : Fin j → V × V) (s n : ℕ) (z : Fin j → ℕ) :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω) (f : Fold G Ω s),
    Fintype.card Ω = n ∧ ∀ i, f.joint (e i).1 (e i).2 = z i

structure Display [Fintype V] [DecidableEq V] (S T : AddSubmonoid ℕ)
    (G : SimpleGraph V) (e : Fin j → V × V) : Prop where
  lower : 3 ≤ fracChromaticNumber G
  exact : ∀ s z, Shows G e s (3*s) z ↔ table S T s z
  spare : ∀ s z, (∀ i, z i ≤ s) → Shows G e s (3*s+1) z

variable [Fintype Ω] [DecidableEq Ω]

lemma sectors (h : x ≠ y) (hn : Fintype.card Ω = 3*s)
    (f : Fold (core G x y j) Ω s) (k : Fin (j+1)) :
    Branch.Sectors s (f.colors (evenAt x k)) (f.colors (oddAt y k)) (f.colors none) :=
  Branch.partition hn (f.size _) (f.size _) (f.size _) (f.separate (fixed_adj h k))
    (f.separate (hub_even ..).symm) (f.separate (hub_odd ..).symm)

theorem trace (h : x ≠ y) (hn : Fintype.card Ω = 3*s)
    (f : Fold (core G x y j) Ω s) {a : Ω} (hx : a ∈ f.colors (old j x))
    (hy : a ∈ f.colors (old j y)) (he : ∀ i, f.joint (left V i) (right V i) = z i) :
    Flexible s z := by
  let p (k : Fin (j+1)) := decide (a ∈ f.colors (evenAt x k))
  have out : a ∉ f.colors none := fun e =>
    disjoint_left.mp (sectors h hn f 0).pr hx e
  have hh (k) : a ∈ f.colors (oddAt y k) ↔ a ∉ f.colors (evenAt x k) := by
    have hu := sectors h hn f k
    exact ⟨fun hv hw => disjoint_left.mp hu.pq hw hv,
      fun hv => ((hu.all a).resolve_left hv).resolve_right out⟩
  have hit (i) : a ∈ f.colors (left V i) ↔ a ∉ f.colors (evenAt x i.castSucc) := by
    simpa only [odd_prev] using hh i.castSucc
  apply of_route (p := p) (fun i => (he i).symm.trans_le (f.joint_le _ _))
  constructor
  · have ha : a ∉ f.colors (evenAt x (Fin.last j)) :=
      (hh _).mp (by rwa [odd_last])
    simp [p,ha,hx,-old_apply]
  intro i
  constructor
  · intro hu
    have hp := Branch.partition hn (f.size (left V i)) (f.size (right V i)) (f.size none)
      (f.joint_zero.mp ((he i).trans hu))
      (f.separate (by simpa using (hub_odd G x y i.castSucc).symm))
      (f.separate (by simpa using (hub_even G x y i.succ).symm))
    have ha : a ∈ f.colors (right V i) ↔ a ∉ f.colors (left V i) :=
      ⟨fun hv hw => disjoint_left.mp hp.pq hw hv,
        fun hv => ((hp.all a).resolve_left hv).resolve_right out⟩
    simp [p,ha,hit]
  · intro hu
    have hp := f.joint_full.mp ((he i).trans hu)
    simp [p,← hp,hit]

variable [Fintype V] [DecidableEq V]

omit [Fintype Ω] [DecidableEq Ω] in
theorem read (h : Signal S T D g G x y)
    (hs : Shows (core G x y j) (pairs V) s (3*s) z) : table S T s z := by
  obtain ⟨Ω,i,k,f,hn,he⟩ := hs
  let l := f.pull (old j) (fun _ _ e => old_adj e x y)
  have hm := ((h 0).tight s (f.joint (old j x) (old j y))).mp
    ⟨Ω,i,k,l,hn,fun _ => rfl⟩
  refine ⟨fun i => (he i).symm.trans_le (f.joint_le _ _),hm.2.1,?_⟩
  by_cases ht : s ∈ T
  · exact Or.inl ht
  have hp := Nat.pos_of_ne_zero (mt hm.2.2 ht)
  obtain ⟨a,ha⟩ := card_pos.mp hp
  exact Or.inr (trace (h 0).distinct hn f (mem_inter.mp ha).1 (mem_inter.mp ha).2 he)

end FracDenom.Parity
