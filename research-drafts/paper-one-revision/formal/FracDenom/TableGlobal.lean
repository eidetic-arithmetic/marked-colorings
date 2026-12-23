/-
With no width bound the global covering matrix suffices. Each
extreme observation still comes from a small integral cover, now
with the global Hadamard bound. This bound applies to all events.
-/
import FracDenom.TableTransfer

open SimpleGraph Finset
namespace FracDenom.Tree
open Balance LPBasis

variable {V I : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {z : ℝ} {N : ℕ}

def Global (G : SimpleGraph V) (f : FracColoring G) :=
  f.weight = fracChromaticNumber G ∧
    ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card V) ∧ Clears q f.w

theorem global_hull [Nonempty V] (G : SimpleGraph V) (J : I → Finset V → Prop) :
    image G J = convexHull ℝ (events J '' {g | Global G g}) := by
  classical
  let R := convexHull ℝ (events J '' {g | Global G g})
  let L (w : Finset V → ℝ) (i : I) := ∑ S ∈ univ.filter (J i), w S
  have hm : Mixtures (fun w => L w ∈ R) := by
    intro x y hx hy u v hu hv e
    have he : L (fun j => u*x j+v*y j) = u • L x + v • L y := by
      funext i
      simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    rw [he]
    exact convex_convexHull ℝ _ hx hy hu hv e
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (convex_image G J))
  · rintro _ ⟨f,hf,rfl⟩
    apply f.induction_at_optimum ‹Nonempty V› hf hm
    intro g h _ q hq hb hc
    exact subset_convexHull ℝ _ ⟨g,⟨h.same.trans hf,q,hq,hb,hc⟩,rfl⟩
  exact Set.image_mono fun _ hg => hg.1

theorem End.global (h : End G a b z) :
    ∃ q, 0 < q ∧ q^2 ≤ (Fintype.card V)^(Fintype.card V) ∧ ∃ p : ℕ, (q:ℝ)*z = p := by
  have : Nonempty V := ⟨a⟩
  have he := h.extreme
  rw [global_hull] at he
  obtain ⟨g,⟨_,q,hq,hb,hc⟩,hg⟩ := extremePoints_convexHull_subset he
  have e := (pair_eq a b g ()).symm.trans (congrFun hg ())
  choose u hu using hc
  refine ⟨q,hq,?_,∑ S ∈ univ.filter (MeetsBoth {a} {b}), u S,?_⟩
  · simpa [sq] using Nat.le_sqrt.mp hb
  rw [← e]
  simp only [eventMass,mul_sum,hu,Nat.cast_sum]

theorem transfer_any (u : InUnit G a b)
    (hn : 56238 + 112000*Nat.clog 2 (Fintype.card V)*Fintype.card V ≤ N) :
    ∃ (H : SimpleGraph (Fin N)) (i j : Fin N) (d x y : ℕ),
      Realizes H i j (3*d) (3*x) (3*y) ∧
      ∀ z, Mass H i j (8/3) z ↔ Mass G a b (fracChromaticNumber G) z := by
  obtain ⟨d,x,y,hd,hb,hx,hy,he⟩ := joint_ends u (fun _ e => e.global)
  have ht : Nat.clog 2 d ≤ Nat.clog 2 (Fintype.card V)*Fintype.card V := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_mul]
    exact hb.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  have hh : 56238+112000*Nat.clog 2 d ≤ N := by rw [mul_assoc] at hn; omega
  obtain ⟨H,i,j,r,g⟩ := Petal.rational hd hx hy hh
  exact ⟨H,i,j,d,x,y,r,fun z => (g z).trans (he z).symm⟩

end FracDenom.Tree
