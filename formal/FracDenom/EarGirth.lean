/-
Cut the extra path at any edge, and assign all original vertices
one common height. The other side of the cut is n steps away.
-/
import FracDenom.EarGraph

open SimpleGraph
namespace FracDenom.Ear
open Theta

variable {V : Type} {G : SimpleGraph V} {a b : V} {n i j g : ℕ}

def offset (n i j : ℕ) := if j ≤ i then i-j else i+n+1-j

def height (i : ℕ) : Vertex V n → ℕ :=
  Sum.elim (fun _ => i) (fun k => offset n i (k.val+1))

theorem along (a b : V) (hi : i ≤ n) (hj : j ≤ n+1) :
    height i (row a b n j) = offset n i j := by
  by_cases hz : j = 0
  · subst j; rw [start]; simp [height,offset]
  by_cases hk : j ≤ n
  · rw [at_interior (by omega) hk]
    change offset n i (j-1+1) = _
    rw [show j-1+1 = j by omega]
  · rw [show j = n+1 by omega,finish]
    change i = _
    unfold offset; split <;> omega

theorem detour (hi : i ≤ n) (w : (graph G a b n).Walk (row a b n i) (row a b n (i+1)))
    (hw : s(row a b n i,row a b n (i+1)) ∉ w.edges) : n ≤ w.length := by
  have step (x y : Vertex V n) (e : (graph G a b n).Adj x y)
      (he : s(row a b n i,row a b n (i+1)) ≠ s(x,y)) : height i y ≤ height i x + 1 := by
    rcases kinds e with ⟨u,v,_,rfl,rfl⟩|⟨k,hk,h⟩
    · exact Nat.le_succ _
    have hn : k ≠ i := by
      rintro rfl
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact he rfl
      · exact he (by rw [Sym2.eq_swap])
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rw [along _ _ hi (by omega),along _ _ hi (by omega)] <;>
      unfold offset <;> split_ifs <;> omega
  have he := distance_bound step w hw
  rw [along _ _ hi (by omega),along _ _ hi (by omega)] at he
  unfold offset at he
  split_ifs at he <;> omega

theorem wide (a b : V) (hg : g ≤ G.egirth) (hn : g ≤ n) : g ≤ (graph G a b n).egirth := by
  let _ : Nonempty V := ⟨a⟩
  apply Girth.protect (Paste.wide_map hg (old V n))
  intro x y e he w hw
  obtain ⟨_,i,hi,h⟩ := (show _ ∨ _ from e).resolve_left he
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hn.trans (detour hi w hw)
  · have hh := detour hi w.reverse (by rw [Walk.edges_reverse,List.mem_reverse,Sym2.eq_swap]; exact hw)
    rw [Walk.length_reverse] at hh
    exact hn.trans hh

end FracDenom.Ear
