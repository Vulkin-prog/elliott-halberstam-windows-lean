module

public import ProofNotes.Removal
public import ProofNotes.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open DirichletCharacter
variable {q l N L r : ℕ} {R H b t : ℝ}

/-! # Fourier bound on the same tuples as in Theorem 2.1

The character group, conductor tests and list of forbidden subgroups
are unchanged. Apply Lemma 8.1 to the shorter zero sums in each slot.
The expansion follows Windows.Tuples with the extra radius parameter. -/

/-- Every coefficient is attached to one of the two ordered halves. -/
def entry (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (i : Slots r) (χ : DC q) :=
  Sum.elim (fun _ => phase H b L t a χ) (fun _ => conj (phase H b L t a χ)) i

def tupleWeight (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (x : Slots r → DC q) :=
  ∏ i, entry H b L t a i (x i)

def tupleSum (r N : ℕ) (R H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ x ∈ kept r q N R, tupleWeight H b L t a x

def tuplesMax (r q N : ℕ) (R H b : ℝ) (L : ℕ) (t : ℝ) :=
  maxNorm (tupleSum (q:=q) r N R H b L t)

def tupleCoeff (H b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (i : Slots r) (χ : DC q) :=
  if χ.IsPrimitive then entry H b L t a i χ else 0

theorem sum_entry_left (a y : UnitClass q) (i : Fin r) :
    ∑ χ ∈ prim q, entry H b L t a (Sum.inl i : Slots r) χ * χ y.val = project H b L t (a * y⁻¹) := by
  refine sum_congr rfl fun χ _ => ?_
  simp only [entry,Sum.elim_inl,phase,Units.val_mul,map_mul,unit_conj,starRingEnd_self_apply]
  ring

theorem sum_entry_right (a y : UnitClass q) (i : Fin r) :
    ∑ χ ∈ prim q, entry H b L t a (Sum.inr i : Slots r) χ * χ y.val = conj (project H b L t (a*y)) := by
  rw [project,map_sum]
  refine sum_congr rfl fun χ _ => ?_
  simp only [entry,Sum.elim_inr,phase,Units.val_mul,map_mul,starRingEnd_self_apply]
  ring

theorem coeff_twist (a y : UnitClass q) (i : Slots r) :
    ‖∑ χ, tupleCoeff H b L t a i χ * χ y.val‖ ≤ peak H b L t q := by
  simp only [tupleCoeff,ite_mul,zero_mul,← sum_filter]
  change ‖∑ χ ∈ prim q, _‖ ≤ _
  cases i with
  | inl j => rw [sum_entry_left]; exact norm_le_maxNorm _ _
  | inr j => rw [sum_entry_right,Complex.norm_conj]; exact norm_le_maxNorm _ _

theorem entry_norm (a : UnitClass q) (i : Slots r) (χ : DC q) :
    ‖entry H b L t a i χ‖ = ‖cut H b L t χ‖ := by
  cases i <;> simp [entry,phase_norm]

theorem tuple_norm (a : UnitClass q) (x : Slots r → DC q) :
    ‖tupleWeight H b L t a x‖ = ∏ i, ‖cut H b L t (x i)‖ := by
  simp only [tupleWeight,norm_prod,entry_norm]

theorem coeff_bound [NeZero q] (a : UnitClass q) :
    FTBound (ι:=Slots r) (tupleCoeff H b L t a) (peak H b L t q) (√(energy H b L t q)) := by
  apply ft_eval
  refine fun i => ⟨fun y => coeff_twist a y i,?_⟩
  rw [Real.sq_sqrt (energy_nn ..),energy,prim,sum_filter]
  exact le_of_eq (sum_congr rfl fun χ _ => by
    by_cases h : IsPrimitive χ <;> simp [tupleCoeff,h,entry_norm])

theorem coeff_sum (a : UnitClass q) (i : Slots r) :
    ∑ χ, tupleCoeff H b L t a i χ =
      Sum.elim (fun _ => project H b L t a) (fun _ => conj (project H b L t a)) i := by
  cases i <;> simp [tupleCoeff,entry,project,prim,sum_filter,map_sum,apply_ite]

theorem full_tuple (a : UnitClass q) :
    ∑ x : Slots r → DC q, ∏ i, tupleCoeff H b L t a i (x i) =
      (↑(‖project H b L t a‖^(2*r)) : ℂ) := by
  rw [← Fintype.prod_sum (κ:=fun _ => DC q) (tupleCoeff H b L t a)]
  simp only [coeff_sum,Fintype.prod_sumElim,prod_const,card_univ,Fintype.card_fin]
  rw [← mul_pow,pow_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.mul_conj']

theorem excluded_point [NeZero q] (a : UnitClass q) (hR : 0 ≤ R) :
    ‖(↑(‖project H b L t a‖^(2*r)) : ℂ) - tupleSum r N R H b L t a‖ ≤
      relationLoss r q N R * peak H b L t q ^ (2*r-1) * √(energy H b L t q) := by
  have ht : tupleSum r N R H b L t a =
      ∑ x ∈ kept r q N R, ∏ i, tupleCoeff H b L t a i (x i) :=
    sum_congr rfl fun x hx => prod_congr rfl fun i _ =>
      (ite_eq_left ((mem_kept.mp hx).1 i)).symm
  rw [← full_tuple,ht]
  exact union_removal (fun _ _ h => ite_eq_right h) (coeff_bound a)
    (peak_nn ..) (Real.sqrt_nonneg _) N hR

theorem excluded_max [NeZero q] (hR : 0 ≤ R) :
    |peak H b L t q ^ (2*r) - tuplesMax r q N R H b L t| ≤
      relationLoss r q N R * peak H b L t q ^ (2*r-1) * √(energy H b L t q) := by
  have h (a : UnitClass q) :
      |‖project H b L t a‖ ^ (2*r) - ‖tupleSum r N R H b L t a‖| ≤
        relationLoss r q N R * peak H b L t q ^ (2*r-1) * √(energy H b L t q) := by
    have he := (abs_norm_sub_norm_le _ _).trans (excluded_point a hR (H:=H) (b:=b) (L:=L)
      (t:=t) (N:=N) (r:=r))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at he
    exact he
  obtain ⟨x,hx⟩ := maxNorm_eq (project (q:=q) H b L t)
  obtain ⟨y,hy⟩ := maxNorm_eq (tupleSum (q:=q) r N R H b L t)
  apply abs_sub_le_iff.mpr
  constructor
  · nth_rw 1 [peak,hx]
    exact (sub_le_sub_left (norm_le_maxNorm _ x) _).trans (abs_le.mp (h x)).2
  · rw [tuplesMax,hy]
    refine (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxNorm _ y) _) _).trans ?_
    linarith [(abs_le.mp (h y)).1]

end
end EHWindow.Short
