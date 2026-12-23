/-
Preserve three data at once when moving an interval to width
three. In addition to the real interval preserve the first tight
fold and all eventual shifts. The input also has price 8/3.
-/
import FracDenom.GapClassify
import FracDenom.TableGlobal

open SimpleGraph
namespace FracDenom.Rounded
open Balance

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {i j : V} {N s t w : ℕ}

def Replica (G : SimpleGraph V) (i j : V) (N : ℕ) :=
  ∃ (H : SimpleGraph (Fin N)) (a b : Fin N) (D : Band) (L : List Band) (s : ℕ),
    Window H a b D L ∧ (∀ z, Mass H a b (8/3) z ↔ Mass G i j (8/3) z) ∧
    FirstFold G s ∧ FirstFold H s ∧ tightGcd H = tightGcd G ∧ ShiftSet H (tightGcd G)

theorem first_small (e : ∃ k, 0 < k ∧ TightFold G k ∧ k ≤ 2^t) :
    ∃ s, FirstFold G s ∧ s ≤ 2^t := by
  classical
  obtain ⟨k,h,f,u⟩ := e
  have r : ∃ s, 0 < s ∧ TightFold G s := ⟨k,h,f⟩
  obtain ⟨p,q⟩ := Nat.find_spec r
  exact ⟨Nat.find r,⟨p,q,fun _ a b => Nat.find_min' r ⟨a,b⟩⟩,
    (Nat.find_min' r ⟨h,f⟩).trans u⟩

theorem copy_data {d x y : ℕ} (hp : fracChromaticNumber G = 8/3)
    (hd : 0 < d) (hb : d ≤ 2^t) (hx : x ≤ y) (hy : y ≤ d)
    (e : ∀ z, Mass G i j (fracChromaticNumber G) z ↔ (x:ℝ)/d ≤ z ∧ z ≤ (y:ℝ)/d)
    (hk : ∃ k, 0 < k ∧ TightFold G k ∧ k ≤ 2^t)
    (hn : 32263+157500*t ≤ N) : Replica G i j N := by
  let D : Band := ⟨d,3*x,3*y,hd,by omega,by omega⟩
  have c : D.bits ≤ t := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hb
  have h : Shows G i j D := by
    refine ⟨hp,fun z => ?_⟩
    rw [hp] at e
    simp only [e,D,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]
  obtain ⟨s,f,q⟩ := first_small hk
  obtain ⟨H,a,b,L,r,l,g,k⟩ := h.transfer f q (N := N) (by omega)
  exact ⟨H,a,b,D,L,s,r,fun z => (r.mass z).trans (h.2 z).symm,f,l,g,k⟩

theorem copy_any (hp : fracChromaticNumber G = 8/3) (u : Tree.InUnit G i j)
    (hn : 32263+157500*Nat.clog 2 (Fintype.card V)*Fintype.card V ≤ N) : Replica G i j N := by
  obtain ⟨d,x,y,hd,hb,hx,hy,e⟩ := Tree.joint_ends u (fun _ f => f.global)
  obtain ⟨s,hs,f,k⟩ := small_tight_fold G
  have r : Fintype.card V ^ Fintype.card V ≤ 2^(Nat.clog 2 (Fintype.card V)*Fintype.card V) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  rw [mul_assoc] at hn
  exact copy_data hp hd (hb.trans r) hx hy e
    ⟨s,hs,f,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (k.trans r)⟩ hn

theorem copy_width (hp : fracChromaticNumber G = 8/3) (u : Tree.InUnit G i j)
    (hw : TreewidthLE G w)
    (hn : 32263+472500*2^(w+1)*Fintype.card V ≤ N) : Replica G i j N := by
  have : Nonempty V := ⟨i⟩
  have h := hw.sup_edge i j
  obtain ⟨d,x,y,hd,hb,hx,hy,e⟩ := Tree.common_ends h u
  obtain ⟨s,hs,k,f⟩ := Tree.tight_fold (h.mono (show G ≤ G ⊔ edge i j from le_sup_left))
  have r := Tree.limit_pow (w+1) (Fintype.card V)
  rw [show 472500*2^(w+1)*Fintype.card V = 157500*(3*2^(w+1)*Fintype.card V) by ring] at hn
  exact copy_data hp hd (hb.trans r) hx hy e
    ⟨s,hs,f,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (k.trans r)⟩ hn

end FracDenom.Rounded
