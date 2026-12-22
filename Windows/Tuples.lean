module

public import Windows.Relations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction.Omega
open DirichletCharacter
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q l N L r : ℕ} {R b t α θ : ℝ}

/-! # Ordered tuples and their Fourier coefficients -/

abbrev Slots (r : ℕ) := Fin r ⊕ Fin r

@[simp] theorem slots_card (r : ℕ) : Fintype.card (Slots r) = 2*r := by
  simp [Slots,two_mul]

/-- Every coefficient is attached to one of the two ordered halves. -/
def entry (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (i : Slots r) (χ : DC q) :=
  Sum.elim (fun _ => phased b L t a χ) (fun _ => conj (phased b L t a χ)) i

def tupleWeight (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (x : Slots r → DC q) :=
  ∏ i, entry b L t a i (x i)

def kept (r q N : ℕ) (R : ℝ) :=
  univ.filter (fun x : Slots r → DC q => (∀ i, (x i).IsPrimitive) ∧ FreeOfRelations N R x)

@[simp] theorem mem_kept {x : Slots r → DC q} :
    x ∈ kept r q N R ↔ (∀ i, (x i).IsPrimitive) ∧ FreeOfRelations N R x := by
  simp [kept]

def tupleSum (r N : ℕ) (R b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ x ∈ kept r q N R, tupleWeight b L t a x

def tuplesMax (r q N : ℕ) (R b : ℝ) (L : ℕ) (t : ℝ) :=
  maxNorm (tupleSum (q:=q) r N R b L t)

def tupleCoeff (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (i : Slots r) (χ : DC q) :=
  if χ.IsPrimitive then entry b L t a i χ else 0

theorem unit_conj (χ : DC q) (a : UnitClass q) :
    χ a⁻¹.val = conj (χ a.val) := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp
    (by rw [χ.unit_norm_eq_one]; exact one_ne_zero : ‖χ a.val‖ ≠ 0))
  rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one,Complex.mul_conj',
    χ.unit_norm_eq_one,Complex.ofReal_one,one_pow]

theorem sum_entry_left (a y : UnitClass q) (i : Fin r) :
    ∑ χ ∈ prim q, entry b L t a (Sum.inl i : Slots r) χ * χ y.val = P b L t (a * y⁻¹) := by
  refine sum_congr rfl fun χ _ => ?_
  simp only [entry,Sum.elim_inl,phased,Units.val_mul,map_mul,unit_conj,starRingEnd_self_apply]
  ring

theorem sum_entry_right (a y : UnitClass q) (i : Fin r) :
    ∑ χ ∈ prim q, entry b L t a (Sum.inr i : Slots r) χ * χ y.val = conj (P b L t (a*y)) := by
  rw [P,map_sum]
  refine sum_congr rfl fun χ _ => ?_
  simp only [entry,Sum.elim_inr,phased,Units.val_mul,map_mul,starRingEnd_self_apply]
  ring

theorem coeff_twist (a y : UnitClass q) (i : Slots r) :
    ‖∑ χ, tupleCoeff b L t a i χ * χ y.val‖ ≤ Pmax b L t q := by
  simp only [tupleCoeff,ite_mul,zero_mul,← sum_filter]
  change ‖∑ χ ∈ prim q, _‖ ≤ _
  cases i with
  | inl j => rw [sum_entry_left]; exact norm_le_maxNorm _ _
  | inr j => rw [sum_entry_right,Complex.norm_conj]; exact norm_le_maxNorm _ _

theorem entry_norm (a : UnitClass q) (i : Slots r) (χ : DC q) :
    ‖entry b L t a i χ‖ = ‖Z b L t χ‖ := by
  cases i <;> simp [entry,phased_norm]

theorem tuple_norm (a : UnitClass q) (x : Slots r → DC q) :
    ‖tupleWeight b L t a x‖ = ∏ i, ‖Z b L t (x i)‖ := by
  simp only [tupleWeight,norm_prod,entry_norm]

theorem coeff_bound [NeZero q] (a : UnitClass q) :
    FTBound (ι:=Slots r) (tupleCoeff b L t a) (Pmax b L t q) (√(V2 b L t q)) := by
  apply ft_eval
  refine fun i => ⟨fun y => coeff_twist a y i,?_⟩
  rw [Real.sq_sqrt (V2_nn ..),V2,prim,sum_filter]
  exact le_of_eq (sum_congr rfl fun χ _ => by
    by_cases h : IsPrimitive χ <;> simp [tupleCoeff,h,entry_norm])

theorem coeff_sum (a : UnitClass q) (i : Slots r) :
    ∑ χ, tupleCoeff b L t a i χ =
      Sum.elim (fun _ => P b L t a) (fun _ => conj (P b L t a)) i := by
  cases i <;> simp [tupleCoeff,entry,P,prim,sum_filter,map_sum,apply_ite]

theorem full_tuple (a : UnitClass q) :
    ∑ x : Slots r → DC q, ∏ i, tupleCoeff b L t a i (x i) =
      (↑(‖P b L t a‖^(2*r)) : ℂ) := by
  rw [← Fintype.prod_sum (κ:=fun _ => DC q) (tupleCoeff b L t a)]
  simp only [coeff_sum,Fintype.prod_sumElim,prod_const,card_univ,Fintype.card_fin]
  rw [← mul_pow,pow_mul,Complex.ofReal_pow,Complex.ofReal_pow,Complex.mul_conj']

theorem excluded_identity [NeZero q] (a : UnitClass q) :
    (↑(‖P b L t a‖^(2*r)) : ℂ) - tupleSum r N R b L t a =
      ∑ x ∈ (forbidden (Slots r) q N R).biUnion id, ∏ i, tupleCoeff b L t a i (x i) := by
  let C := (forbidden (Slots r) q N R).biUnion id
  have he : kept r q N R ⊆ univ \ C := fun x hx =>
    Finset.mem_sdiff.mpr ⟨mem_univ _,(free_iff x).mp (mem_kept.mp hx).2⟩
  have ht : tupleSum r N R b L t a =
      ∑ x ∈ univ \ C, ∏ i, tupleCoeff b L t a i (x i) := by
    refine Eq.trans (b:=∑ x ∈ kept r q N R, ∏ i, tupleCoeff b L t a i (x i)) ?_ (sum_subset he ?_)
    · exact sum_congr rfl fun x hx => prod_congr rfl fun i _ =>
        (ite_eq_left ((mem_kept.mp hx).1 i)).symm
    intro x hx hh
    have hu : ¬ ∀ i, (x i).IsPrimitive :=
      fun h => hh (mem_kept.mpr ⟨h,(free_iff x).mpr (Finset.mem_sdiff.mp hx).2⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hu
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  rw [← full_tuple,ht,sub_eq_iff_eq_add',sum_sdiff (subset_univ C)]

def relationLoss (r q N : ℕ) (R : ℝ) :=
  (expense (relationCount (Slots r) q N) (2*r*Ω q.totient):ℝ) * √(choices q N R)

theorem relationLoss_nn (r q N : ℕ) (R : ℝ) : 0 ≤ relationLoss r q N R := by unfold relationLoss; positivity

theorem excluded_point [NeZero q] (a : UnitClass q) (hR : 0 ≤ R) :
    ‖(↑(‖P b L t a‖^(2*r)) : ℂ) - tupleSum r N R b L t a‖ ≤
      relationLoss r q N R * Pmax b L t q ^ (2*r-1) * √(V2 b L t q) := by
  rw [excluded_identity]
  have hD : 0 ≤ choices q N R := by unfold choices; positivity
  have h := coset_union (coeff_bound (b:=b) (L:=L) (t:=t) (r:=r) a)
    (Pmax_nn ..) (Real.sqrt_nonneg _) hD (forbidden (Slots r) q N R)
    (fun _ he => forbidden_thin he)
  rw [slots_card,card_DC] at h
  have hp := Pmax_nn b L t q
  exact h.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (expense_mono (forbidden_card _ q N R) le_rfl)) (by positivity)).trans_eq
      (by unfold relationLoss; ring))

theorem excluded_max [NeZero q] (hR : 0 ≤ R) :
    |Pmax b L t q ^ (2*r) - tuplesMax r q N R b L t| ≤
      relationLoss r q N R * Pmax b L t q ^ (2*r-1) * √(V2 b L t q) := by
  have h (a : UnitClass q) :
      |‖P b L t a‖ ^ (2*r) - ‖tupleSum r N R b L t a‖| ≤
        relationLoss r q N R * Pmax b L t q ^ (2*r-1) * √(V2 b L t q) := by
    have he := (abs_norm_sub_norm_le _ _).trans (excluded_point a hR (b:=b) (L:=L)
      (t:=t) (N:=N) (r:=r))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at he
    exact he
  obtain ⟨x,hx⟩ := maxNorm_eq (P (q:=q) b L t)
  obtain ⟨y,hy⟩ := maxNorm_eq (tupleSum (q:=q) r N R b L t)
  apply abs_sub_le_iff.mpr
  constructor
  · nth_rw 1 [Pmax,hx]
    exact (sub_le_sub_left (norm_le_maxNorm _ x) _).trans (abs_le.mp (h x)).2
  · rw [tuplesMax,hy]
    refine (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_maxNorm _ y) _) _).trans ?_
    linarith [(abs_le.mp (h y)).1]

end
end EHWindow
