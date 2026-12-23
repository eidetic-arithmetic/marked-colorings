/-
Read a complete marked histogram as the image of one integral
point. A summand retains its fold, all names up to transport,
and the number of spare symbols, including blanks.
-/
import FracDenom.ExcessMatrix
import FracDenom.Across

open Finset SimpleGraph
namespace FracDenom.Excess
open Tables Tables.Across LPBasis

variable {V M : Type} {G : SimpleGraph V} {P : Finset V} {r d k m : ℕ}

def sites (r m : ℕ) := 2*r+2*m+1
def links (r m : ℕ) := 3*r+2*m
def rows (r m : ℕ) := sites r m + links r m
def columns (r m : ℕ) := 2^sites r m + links r m
def bound (r m : ℕ) := columns r m * rayBound (rows r m)

namespace Core
variable (C : Core G P r)

theorem dimensions (hp : P.card ≤ m+1) :
    Fintype.card C.Row ≤ rows r m ∧ Fintype.card C.Col ≤ columns r m := by
  have hu : C.sites.card ≤ Excess.sites r m := by
    unfold Excess.sites; have := C.size; omega
  have he : C.links.card ≤ Excess.links r m := by
    unfold Excess.links; have := C.count; omega
  simp only [Row,Col,Fintype.card_sum,Fintype.card_finset,Fintype.card_coe,rows,columns]
  exact ⟨Nat.add_le_add hu he,Nat.add_le_add (Nat.pow_le_pow_right (by omega) hu) he⟩

variable [DecidableEq V] [Fintype M] [DecidableEq M] (o : C.sites) (a : M → C.sites)

def report (z : C.Col → ℕ) : Record M := (C.loadAt z o,Tables.observe a (C.weights z))

omit [DecidableEq M] in
theorem report_add (z w : C.Col → ℕ) :
    C.report o a (z+w) = C.report o a z + C.report o a w := by
  refine Prod.ext (C.load_add ..) (funext fun b => ?_)
  simp [report,Tables.observe,weights,sum_add_distrib]

theorem report_size {z : C.Col → ℕ} (hz : Point (C.table o) (C.rhs o) d z) :
    Across.size (C.report o a z) = 2 * (C.report o a z).1 + d := by
  classical
  change ∑ b, ∑ A ∈ univ.filter (fun A => bits a A = b), C.weights z A = _
  rw [sum_fiberwise]
  exact ((C.point_iff ..).mp hz).total

variable [Fintype V]

theorem encode_record {x : Record M} (hx : x ∈ laws G (fun i => (a i).val))
    (hd : Across.size x = 2*x.1+d) :
    ∃ z, Point (C.table o) (C.rhs o) d z ∧ C.report o a z = x := by
  obtain ⟨Ω,i,j,F,hF,hz⟩ := Across.mem.mp hx
  have hn := hF.trans hd
  obtain ⟨z,ht,he,hl⟩ := C.encode o (C.retain F) hn (C.read hn F)
  refine ⟨z,ht,Prod.ext hl ?_⟩
  change Tables.observe a (C.weights z) = x.2
  rw [he,← hz]
  exact Tables.same fun _ => rfl

theorem decode_record {z : C.Col → ℕ} (hz : Point (C.table o) (C.rhs o) d z) :
    C.report o a z ∈ laws G (fun i => (a i).val) := by
  obtain ⟨F,hf,he⟩ := C.decode o z hz
  obtain ⟨Y,hy⟩ := C.fill (Fintype.card_fin _) F hf o
  refine Across.mem.mpr ⟨_,inferInstance,inferInstance,Y,
    (Fintype.card_fin _).trans (C.report_size o a hz).symm,?_⟩
  change Tables.observe _ Y.mult = Tables.observe a (C.weights z)
  rw [he]
  exact Tables.same fun i => hy (a i)

include o in
theorem piece (hp : P.card ≤ m+1) {x : Record M} (hx : x ∈ laws G (fun i => (a i).val))
    (hd : Across.size x = 2*x.1+d) (hb : bound r m < d) :
    ∃ u v : Record M, ∃ j, u+v = x ∧ u ∈ laws G (fun i => (a i).val) ∧
      v ∈ laws G (fun i => (a i).val) ∧ Across.size u = 2*u.1+j ∧
      Across.size v = 2*v.1+(d-j) ∧ 0 < j ∧ j ≤ rayBound (rows r m) ∧ j < d := by
  obtain ⟨z,hz,hx'⟩ := C.encode_record o a hx hd
  have hr : 0 < rows r m := by unfold rows Excess.sites; omega
  obtain ⟨hu,he⟩ := C.dimensions hp
  obtain ⟨j,w,hj,hm,hl,hs,hw,hv⟩ :=
    Excess.split (C.unit o) hr hu hz ((Nat.mul_le_mul_right _ he).trans_lt hb)
  refine ⟨_,_,j,?_,C.decode_record o a hw,C.decode_record o a hv,
    C.report_size o a hw,C.report_size o a hv,hj,hm,hl⟩
  rw [← C.report_add,add_tsub_cancel_of_le hs,hx']

end Core
end FracDenom.Excess
