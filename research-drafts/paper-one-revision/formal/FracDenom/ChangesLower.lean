/-
For a nonedge, both boundary prices are ordinary fold prices.
A step of the intersection costs at most one symbol, without
any assumption on the neighborhoods of the endpoints.
-/
import FracDenom.ChangesPath
import FracDenom.Corner
import FracDenom.Exchange

open Finset SimpleGraph
namespace FracDenom.Changes
open Swing

variable {V : Type} {G : SimpleGraph V} {x y : V} {s z t n k : ℕ}

noncomputable def identify (G : SimpleGraph V) (x y : V) :=
  Corner.graph G x (Direct.single y) (fun _ => true)

theorem identified (hx : x ≠ y) (hy : ¬G.Adj x y) :
    pairCount G x y s n s ↔ HasFold (identify G x y) s n := by
  have h : FreeMarks G x (Direct.single y) :=
    ⟨fun _ _ _ => Subsingleton.elim ..,fun _ h => h.elim hx.symm (fun e => hy e.symm),
      fun _ _ e => e.ne rfl⟩
  have he := Corner.occurs_iff h (fun _ => true) s n
  rw [show Corner.counts (fun _ : Unit => true) s = fun _ => s from
    funext (fun _ => by simp [Corner.counts])] at he
  exact he

theorem one_step (hx : x ≠ y) (hy : ¬G.Adj x y) (h : pairCount G x y s n z)
    (ht : t ≤ s) (hl : z ≤ t+1) (hu : t ≤ z+1) : pairCount G x y s (n+1) t := by
  obtain ⟨A,i,j,f,rfl,hf⟩ := h
  have he : f.joint x y = z := hf ()
  have ha : ¬Touch G y x := fun e => e.elim hx.symm (fun a => hy a.symm)
  obtain ⟨g,hg,_⟩ := f.extend.change_one f.fresh ha t ht
    (by rw [f.joint_extend,he]; exact hl) (by rw [f.joint_extend,he]; exact hu)
  exact ⟨_,inferInstance,inferInstance,g,Fintype.card_option,fun _ => hg⟩

theorem move (hx : x ≠ y) (hy : ¬G.Adj x y) (h : pairCount G x y s n z)
    (ht : t ≤ s) (hl : z ≤ t+k) (hu : t ≤ z+k) : pairCount G x y s (n+k) t := by
  have hz : z ≤ s := h.bounded ()
  induction k generalizing t with
  | zero => rwa [add_zero,show t = z by omega]
  | succ k ih =>
    let m := max (z-k) (min t (z+k))
    have hm := ih (t := m) (by unfold m; omega) (by unfold m; omega) (by unfold m; omega)
    exact one_step hx hy hm ht (by unfold m; omega) (by unfold m; omega)

variable [Fintype V] {a b : ℕ → ℕ}

structure Pair (G : SimpleGraph V) (x y : V) (a b : ℕ → ℕ) : Prop where
  distinct : x ≠ y
  missing : ¬ G.Adj x y
  joined : ∀ s, foldPrice (G ⊔ edge x y) s = foldPrice G s + a s
  merged : ∀ s, foldPrice (identify G x y) s = foldPrice G s + b s

def penalty (a b : ℕ → ℕ) (s z : ℕ) := max (a s-z) (b s+z-s)

theorem Pair.lower (h : Pair G x y a b) (hz : pairCount G x y s n z) :
    foldPrice G s + penalty a b s z ≤ n := by
  classical
  have ht : z ≤ s := hz.bounded ()
  have hu : foldPrice G s ≤ n := by
    obtain ⟨A,i,_,f,he,_⟩ := hz
    exact HasFold.bound ⟨A,i,he,⟨f⟩⟩
  have hl := ((pairCount.join_iff h.distinct).mp
    (move (k := z) h.distinct h.missing hz (Nat.zero_le _) (by omega) (by omega))).bound
  have hr := ((identified h.distinct h.missing).mp
    (move (k := s-z) h.distinct h.missing hz le_rfl (by omega) (by omega))).bound
  rw [h.joined] at hl
  rw [h.merged] at hr
  unfold penalty
  omega

theorem Pair.cap (h : Pair G x y a b) (s : ℕ) : a s + b s ≤ s := by
  classical
  obtain ⟨A,i,he,⟨f⟩⟩ := foldPrice.has G s
  have hl := h.lower (s := s) (z := f.joint x y)
    ⟨_,i,inferInstance,f,he,fun _ => rfl⟩
  unfold penalty at hl
  omega

end FracDenom.Changes
