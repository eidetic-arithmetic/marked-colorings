/-
Adding a pendant path preserves all tests and the
matching of missing edges.
-/
import FracDenom.ParityCarry

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram Girth ColoringTransport

variable {V : Type} {s n j D g : ℕ} {G : SimpleGraph V} {e : Fin j → V × V}
    {S T : AddSubmonoid ℕ} {z : Fin j → ℕ}

def shifted (e : Fin j → V × V) (m : ℕ) (i : Fin j) :=
  (Branch.old V m (e i).1,Branch.old V m (e i).2)

theorem disjoint_ends (h : Optional G e) (i : Fin j) : (e i).1 ≠ (e i).2 :=
  fun he => Bool.false_ne_true (congrArg Prod.snd (h.independent
    (show endpoint e (i,false) = endpoint e (i,true) from he)))

theorem shift (h : Optional G e) (a : V) (m : ℕ) (A : Finset (Fin j)) :
    Diagram.select (Branch.tail G a m) (shifted e m) A =
      Branch.tail (Diagram.select G e A) a m := by
  induction A using Finset.induction_on with
  | empty => rw [select_empty,select_empty]
  | insert i A _ ih =>
    rw [select_insert,select_insert,ih,Branch.tail,Branch.tail,Series.graph,Series.graph,
      map_sup_edge _ _ (disjoint_ends h i),sup_right_comm]
    rfl

theorem shifted_optional (h : Optional G e) (a : V) (m : ℕ) :
    Optional (Branch.tail G a m) (shifted e m) := by
  have he (p) : endpoint (shifted e m) p = Branch.old V m (endpoint e p) := by
    rcases p with ⟨_,_|_⟩ <;> rfl
  exact ⟨fun i j hij => h.independent ((Branch.old V m).injective
    ((he i).symm.trans (hij.trans (he j)))),fun _ h₁ => h.absent _ (left_adj h₁)⟩

theorem Shows.more (hn : 2*s ≤ n) (h : Shows G e s n z) (a : V) (m : ℕ) :
    Shows (Branch.tail G a m) (shifted e m) s n z := by
  obtain ⟨Ω,i,k,f,rfl,hf⟩ := h
  obtain ⟨u,hu⟩ := Branch.add_lists a m hn f
  refine ⟨Ω,i,k,u,rfl,fun i => ?_⟩
  rw [← hf,Fold.joint,Fold.joint,shifted,hu,hu]

theorem Shows.less {a : V} {m : ℕ}
    (h : Shows (Branch.tail G a m) (shifted e m) s n z) : Shows G e s n z := by
  obtain ⟨Ω,i,k,f,hc,hf⟩ := h
  exact ⟨Ω,i,k,f.pull (Branch.old V m) (fun _ _ e => Or.inl (map_adj_apply.mpr e)),hc,hf⟩

variable [Fintype V] [DecidableEq V]

theorem Installed.more (h : Installed S T D g G e) (a : V) (m : ℕ) :
    Installed S T (D+2) g (Branch.tail G a m) (shifted e m) := by
  refine ⟨⟨?_,fun s z => ?_,fun s z hz => Shows.more (by omega) (h.spare _ _ hz) a m⟩,
    shifted_optional h.switches a m,
    Series.connected _ _ _ _ h.linked (connected_pathGraph_add_one _),?_,?_⟩
  · apply le_fracChromaticNumber
    intro f
    let r := Series.one G (pathGraph (m+1)) a 0
    exact h.lower.trans ((fracChromaticNumber_le (pullFrac r (fun e => r.map_adj e) f)).trans_eq
      (pullFrac_weight _ _ _))
  · rw [← h.exact]
    exact ⟨Shows.less,fun he => he.more (by omega) a m⟩
  · rw [shift h.switches]
    exact Series.degree (DegLE.of_le (by omega) h.degree) (DegLE.of_le (by omega) (Branch.path_degree _))
      (Nat.add_le_add (h.degree _) (Branch.path_degree _ _))
  · rw [shift h.switches]
    exact wedge a 0 h.wide (Branch.path_wide ..)

end FracDenom.Parity
