/-
Assign one place to each logical input vertex. Group sizes are
controlled by a fixed alphabet. We may send a chosen vertex to
each end of the numbering and add isolated labels everywhere else.
-/
import FracDenom.LaneProgram
import FracDenom.BoardSpare
import FracDenom.MassAsymptotic
import FracDenom.PairSets

open SimpleGraph

namespace FracDenom.Board.Lane

variable {A B : Type} {n w : ℕ} {G : SimpleGraph A} {a b : A}

structure Placement (G : SimpleGraph A) (a b : A) (n w : ℕ) where
  put : A ↪ Label n w
  anchor : put a = last n w
  output : put b = first n w
  local_edge : Local (G.map put)

noncomputable def place [Fintype B] (hn : 0 < n) (level : A → Fin (n+1)) (code : A → B)
    (inj : ∀ x y, level x = level y → code x = code y → x = y)
    (ha : level a = Fin.last n) (hb : level b = 0)
    (he : ∀ ⦃x y⦄, G.Adj x y → (level x).val ≤ (level y).val+1 ∨ (level x).val = n) :
    Placement G a b n (Fintype.card B) := by
  let w := Fintype.card B
  let k (x) : Fin (w+1) := (Fintype.equivFin B (code x)).castSucc
  let p (i : Fin (n+1)) := if i = 0 then Equiv.swap (k b) 0 else Equiv.swap (k a) (Fin.last w)
  let m : A ↪ Label n w := ⟨fun x => (level x,p (level x) (k x)),by
    intro x y e
    have ee : level x = level y := congrArg Prod.fst e
    have ef : p (level x) (k x) = p (level y) (k y) := congrArg Prod.snd e
    rw [ee] at ef
    exact inj _ _ ee ((Fintype.equivFin B).injective (Fin.castSucc_injective _
      ((p _).injective ef)))⟩
  have hh : Fin.last n ≠ 0 := fun e => hn.ne' (congrArg Fin.val e)
  refine ⟨m,?_,?_,?_⟩
  · simp [m,p,ha,hh,last,w]
  · simp [m,p,hb,first,w]
  · intro x y e
    obtain ⟨r,s,hr,rfl,rfl⟩ := (map_adj m G x y).mp e
    exact he hr

namespace Placement
variable (P : Placement G a b n w) {s z d : ℕ}

noncomputable abbrev network := (tracks n w).network (G.map P.put)

theorem lift (hn : 3*s ≤ d) (e : pairCount G a b s d z) :
    pairCount P.network (right n w) (left n w) s d z := by
  classical
  obtain ⟨Ω,i,j,f,hf,he⟩ := e
  let _ : Nonempty A := ⟨a⟩
  let r := Function.invFun P.put
  have hr : Function.LeftInverse r P.put := Function.leftInverse_invFun P.put.injective
  have hm : ∀ ⦃x y⦄, (G.map P.put).Adj x y → G.Adj (r x) (r y) := by
    intro x y e
    obtain ⟨x,y,h,rfl,rfl⟩ := (map_adj _ _ _ _).mp e
    rw [hr,hr]; exact h
  obtain ⟨g,hg⟩ := (tracks n w).fill (hn.trans_eq hf.symm) (f.pull r hm)
  refine ⟨Ω,i,j,g,hf,fun _ => ?_⟩
  change (g.colors ((tracks n w).tip (last n w)) ∩
    g.colors ((tracks n w).tip (first n w))).card = z
  rw [← P.anchor,← P.output,← hg,← hg]
  change (f.colors (r (P.put a)) ∩ f.colors (r (P.put b))).card = z
  rw [hr,hr]; exact he ()

theorem read [Fintype A] [DecidableEq A] (f : FracColoring P.network) (hf : f.weight = 3) :
    ∃ g : FracColoring G, g.weight = 3 ∧
      eventMass f.w {right n w} {left n w} = eventMass g.w {a} {b} := by
  obtain ⟨g,hg,_,he⟩ := (tracks n w).from_array (covers P.local_edge) f hf
  refine ⟨pullColoring G P.put g,(pullColoring_weight ..).trans hg,?_⟩
  rw [Direct.mapped_mass,P.anchor,P.output]
  exact fullLaw_pair he (last n w) (first n w)

end Placement
end FracDenom.Board.Lane
