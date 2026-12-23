/-
Identifying two marked vertices takes the pointwise maximum
of the entire cost tables, including away from tight folds.
-/
import FracDenom.SwingCost

open Finset SimpleGraph
namespace FracDenom.Swing

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    {F K : ℕ → ℕ → ℕ} {s z n : ℕ}

def marks (x y : V) (i : Bool) : V := if i then y else x

theorem marks_inj {x y : V} (h : x ≠ y) : Function.Injective (marks x y) := by
  rintro (_|_) (_|_) <;> simp [marks,h,Ne.symm h]

theorem paste_pair {a : Bool → V} {b : Bool → W}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    pairCount (Paste.graph G H ha b) (Paste.left V b (a false)) (Paste.left V b (a true))
        s n z ↔ pairCount G (a false) (a true) s n z ∧ pairCount H (b false) (b true) s n z := by
  constructor
  · intro h
    refine ⟨Occurs.pull (Paste.one G H ha b) (fun _ _ e => (Paste.one G H ha b).map_adj e)
      (a false) (Direct.single (a true)) h,?_⟩
    apply Occurs.pull (Paste.two G H ha b) (fun _ _ e => (Paste.two G H ha b).map_adj e)
      (b false) (Direct.single (b true))
    change pairCount _ (Paste.right ha b (b false)) (Paste.right ha b (b true)) _ _ _
    rwa [Paste.meet ha hb,Paste.meet ha hb]
  rintro ⟨⟨A,i,j,u,hn,hu⟩,h⟩
  have hx : u.joint (a false) (a true) = z := hu ()
  rw [← hn,← hx] at h
  obtain ⟨v,hv,hw⟩ := (PairSets.iff (u.size (a false)) (u.size (a true))).mpr h
  obtain ⟨w,he,_⟩ := Paste.combine ha hb u v (by rintro (_|_); exact hv.symm; exact hw.symm)
  refine ⟨A,i,j,w,hn,fun _ => ?_⟩
  change w.joint _ (Paste.left V b (a true)) = z
  rw [Fold.joint,he,he]
  exact hx

theorem Cost.paste (h : Cost F) (k : Cost K) : Cost (fun s z => max (F s z) (K s z)) := by
  classical
  obtain ⟨V,i,G,x,y,hc,hd,h⟩ := h
  obtain ⟨W,j,H,u,v,kc,kd,k⟩ := k
  let b := marks u v
  have ha := marks_inj hd
  have hb := marks_inj kd
  refine ⟨_,inferInstance,Paste.graph G H ha b,Paste.left V b x,Paste.left V b y,
    Paste.connected ha hb hc kc,fun e => hd ((Paste.left V b).injective e),?_⟩
  intro s z n
  refine (paste_pair ha hb).trans ?_
  change pairCount G x y s n z ∧ pairCount H u v s n z ↔ _
  rw [h,k,max_le_iff]
  tauto

theorem Cost.collect {I : Type} (T : Finset I) (R : I → ℕ → ℕ → ℕ) (h : Cost F)
    (hR : ∀ i ∈ T, Cost (R i)) :
    Cost (fun s z => max (F s z) (T.sup fun i => R i s z)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert i T hi ih =>
    convert (hR i (mem_insert_self ..)).paste (ih (fun j hj => hR _ (mem_insert_of_mem hj))) using 1
    funext s z
    rw [sup_insert]
    exact max_left_comm _ _ _

end FracDenom.Swing
