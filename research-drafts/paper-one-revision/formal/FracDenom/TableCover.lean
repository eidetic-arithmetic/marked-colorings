/-
Turn compatible cleared tables into one integral cover on the whole
graph. Its restriction to each bag recovers the original table,
even if some coverage inequalities were strict.
-/
import FracDenom.TableProgram
import FracDenom.Cleared

open SimpleGraph Finset
namespace FracDenom.Tree
open LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t k : ℕ} {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}
    {z : V → Finset V → ℝ} {w : V → Finset V → ℕ}

theorem Plan.cover (p : Plan G t B rk par r) (h : Loc G B rk par z) (hk : 0 < k)
    (hw : ∀ v S, (w v S : ℝ) = k*z v S) :
    ∃ f : FracColoring G, restrict B f = z ∧ Clears k f.w := by
  obtain ⟨hm,hs,hc⟩ := h.scaled hw
  have hi : Function.Injective rk :=
    fun u v => p.elim.inj u (mem_univ _) v (mem_univ _)
  let n := ∑ S, w r S
  have ht : ∀ v, ∑ S, w v S = n := hm.total (fun v e => (p.next v e).1) p.root hi
  obtain ⟨J,hJ,he⟩ := hm.realize p.elim p.next hs ht
  let u (I : Finset V) := (hist J univ I : ℝ)/k
  have hi (I : Finset V) (ha : ¬G.IsIndepSet (I : Set V)) : u I = 0 := by
    have e : univ.filter (fun i => J i = I) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hg => ha ((mem_filter.mp hg).2 ▸ hJ i)
    simp [u,hist,e]
  have hv (v : V) : 1 ≤ ∑ I ∈ univ.filter (fun I => v ∈ I), u I := by
    have hv := he v (fun S => v ∈ S)
    simp only [mem_inter,p.elim.mem v (mem_univ _),and_true] at hv
    unfold u
    rw [← Finset.sum_div,← Nat.cast_sum,hist_filter,hv,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hc v
  let f : FracColoring G := ⟨u,fun I => by unfold u; positivity,hi,hv⟩
  refine ⟨f,?_,fun I => ⟨hist J univ I,mul_div_cancel₀ _ (by positivity)⟩⟩
  funext v S
  have a := he v (fun U => U = S)
  rw [sum_filter] at a
  simp only [sum_ite_eq',mem_univ,ite_true] at a
  unfold restrict
  change ∑ I ∈ univ.filter (fun I => I ∩ B v = S), u I = _
  unfold u
  rw [← Finset.sum_div,← Nat.cast_sum,hist_filter,a,hw,mul_div_cancel_left₀ _ (by positivity)]

theorem Plan.recover (p : Plan G t B rk par r) {x : Col G B → ℝ}
    (hx : Feas (mat G B rk par) rhs x) (hk : 0 < k) (hc : Clears k x) :
    ∃ f : FracColoring G, restrict B f = ext x ∧ Clears k f.w ∧
      f.weight = obj (cost G B r) x := by
  have h (v S) : ∃ n : ℕ, (n:ℝ) = k*ext x v S := by
    unfold ext
    split_ifs with e
    · obtain ⟨n,hn⟩ := hc (.inl ⟨(v,S),e⟩)
      exact ⟨n,hn.symm⟩
    exact ⟨0,by simp⟩
  choose w hw using h
  obtain ⟨f,he,hf⟩ := p.cover (loc_of_feas hx) hk hw
  exact ⟨f,he,hf,by rw [obj_eq,← he,restrict_total]⟩

end FracDenom.Tree
