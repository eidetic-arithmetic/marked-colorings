/-
One protected core for every odd length and every even balanced
cut budget. All changes to the lists take place off the marks.
-/
import FracDenom.StretchFrame

open SimpleGraph Finset
namespace FracDenom.Stretch
open Excess Tables
open Ladder (Trip)

variable {V M Ω : Type} [DecidableEq V] [Fintype M] {G : SimpleGraph V}
    {a : M → V} {r k d t D : ℕ} {z : Record M} {S : Finset V}

def Moves (D d : ℕ) := ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (k : ℕ),
  Fintype.card Ω = 2*k+d →
  ∃ R : State Ω k → State Ω k → Prop, (∀ A B, R A B → R B A) ∧ (∀ A, ∃ B, R A B) ∧
    ∀ n A B, Trip R n A B ↔ miss n A.val B.val ≤ n*D

theorem at_price (ht : Odd t) (d : ℕ) : Moves (t*d) d := by
  intro Ω _ _ k hn
  exact ⟨Trip apart t,fun _ _ h => backwards sym h,fun A => walk_to (total hn) A t,
    fun _ A B => one_link ht hn A B⟩

theorem at_balance (he : Even D) : Moves D 0 := by
  intro Ω _ _ k hn
  rw [add_zero] at hn
  exact ⟨near D,near_sym,near_total hn,fun _ A B => balanced he hn A B⟩

variable (C : Core G S r)

def Routes (D : ℕ) (w : Cuts C.sites) :=
  ∀ i, cost w (C.len i) (C.src i) (C.dst i) ≤ C.len i*D

def OnCore (b : M → C.sites) (D d : ℕ) (z : Record M) :=
  ∃ w : Cuts C.sites, Flat z.1 d w ∧ Routes C D w ∧ Tables.observe b w = z.2

variable [Fintype V] {b : M → C.sites}

theorem compress (h : Moves D d) (hb : ∀ i, (b i).val = a i) (hz : Frame G a D d z) :
    OnCore C b D d z := by
  obtain ⟨w,hw,hc,hu⟩ := hz
  obtain ⟨F,rfl⟩ := hw.expand
  obtain ⟨R,hs,ht,hr⟩ := h _ _ (Fintype.card_fin (2*z.1+d))
  let X (i) : State (Fin (2*z.1+d)) z.1 := ⟨F.colors i,F.size i⟩
  have he : ∀ ⦃i j⦄, G.Adj i j → R (X i) (X j) := by
    intro i j he
    apply one.mp; rw [hr,one_mul]
    have hl := hc he
    rw [cost_mult] at hl
    exact hl
  have hf := (C.represents _ R hs ht X).mpr ⟨X,he,fun _ _ => rfl⟩
  let Y : Lists C.sites _ z.1 := F.pull Subtype.val (fun _ _ h => False.elim h)
  refine ⟨Y.mult,⟨(count_mult Y).trans (Fintype.card_fin _),load_mult Y⟩,?_,?_⟩
  · intro i
    rw [cost_mult]
    exact (hr _ _ _).mp (hf _ i.property)
  rw [← hu]
  exact Tables.same (fun i => congrArg F.colors (hb i))

theorem restore (o : C.sites) (h : Moves D d) (hb : ∀ i, (b i).val = a i)
    (hz : OnCore C b D d z) : Frame G a D d z := by
  obtain ⟨w,hw,hc,hu⟩ := hz
  obtain ⟨F,rfl⟩ := hw.expand
  obtain ⟨R,hs,ht,hr⟩ := h _ _ (Fintype.card_fin (2*z.1+d))
  let f (v : V) : C.sites := if h : v ∈ C.sites then ⟨v,h⟩ else o
  have hf (i : C.sites) : f i.val = i := by simp [f,i.property]
  let X (i : V) : State (Fin (2*z.1+d)) z.1 := ⟨F.colors (f i),F.size _⟩
  have he : Good R C.links X := by
    intro l hl
    rw [hr]
    have hh := hc ⟨l,hl⟩
    rw [cost_mult] at hh
    have hx : f l.x = C.src ⟨l,hl⟩ := hf (C.src ⟨l,hl⟩)
    have hy : f l.y = C.dst ⟨l,hl⟩ := hf (C.dst ⟨l,hl⟩)
    simpa only [X,hx,hy,Core.len] using hh
  obtain ⟨Y,hy,hi⟩ := (C.represents _ R hs ht X).mp he
  let Z : Lists V _ z.1 := ⟨fun v => (Y v).val,fun _ => (Y _).property,fun _ _ h => False.elim h⟩
  refine ⟨Z.mult,⟨(count_mult Z).trans (Fintype.card_fin _),load_mult Z⟩,?_,?_⟩
  · intro i j hj
    have he := (hr 1 _ _).mp (one.mpr (hy hj))
    rw [one_mul] at he
    rw [cost_mult]
    exact he
  rw [← hu]; apply Tables.same
  intro i
  change (Y (a i)).val = _
  rw [← hb i,hi _ (b i).property]
  simp only [X,hf]

end FracDenom.Stretch
