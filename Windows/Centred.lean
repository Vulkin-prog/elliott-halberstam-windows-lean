module

public import Windows.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


/-! # A discrete form of both discrepancies

Centre at the actual sum for modulus one. This works simultaneously for the
sharp and the weighted counts. In particular we can perform Abel summation
on a finite interval, with the same coefficients in the reverse implication.
-/

def coeff (a : UnitClass q) (n : ℕ) := (mark a n - 1/φ q)*Λ n

def prefixSum (y : ℝ) (a : UnitClass q) := ∑ n ∈ moduli y, coeff a n

def prefixMax (y : ℝ) (q : ℕ) := maxNorm (fun a : UnitClass q => (prefixSum y a:ℂ))

def sample (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) := Wt b L t (n/X L)

def discrete (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :=
  ∑ n ∈ cut L, (coeff a n:ℂ)*sample b L t n

def discreteMax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := maxNorm (discrete (q:=q) b L t)

def discreteSum (b : ℝ) (V : ℕ → ℝ) (L : ℕ) (t : ℝ) :=
  ∑ q ∈ moduli (V L), discreteMax b L t q

def DiscreteTest (b : ℝ) (V : ℕ → ℝ) := Saves X (discreteSum b V)

theorem coeff_abs (a : UnitClass q) (n : ℕ) :
    |coeff a n| ≤ mark a n * Λ n + (1/φ q)*Λ n := by
  rw [coeff,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,← add_mul]
  apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
  simpa only [abs_of_nonneg (mark_nn ..),abs_of_nonneg (div_nonneg zero_le_one (φ_nn q))]
    using abs_sub (mark a n) (1/φ q)

@[simp] theorem φ_one : φ 1 = 1 := by simp [φ]

theorem prefix_eq (y : ℝ) (a : UnitClass q) :
    prefixSum y a = Δ y a - Δ y (1 : UnitClass 1) / φ q := by
  simp only [prefixSum,coeff,sub_mul,sum_sub_distrib,Δ,mark_one,one_mul,φ_one,div_one,
    ← mul_sum]
  ring

theorem prefixMax_nn (y : ℝ) (q : ℕ) : 0 ≤ prefixMax y q := maxNorm_nn _
theorem discreteMax_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    0 ≤ discreteMax b L t q := maxNorm_nn _
theorem discreteSum_nn (b : ℝ) (V : ℕ → ℝ) (L : ℕ) (t : ℝ) :
    0 ≤ discreteSum b V L t := sum_nonneg fun _ _ => discreteMax_nn ..

theorem prefix_le (y : ℝ) (a : UnitClass q) : |prefixSum y a| ≤ prefixMax y q := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  exact norm_le_maxNorm (fun a : UnitClass q => (prefixSum y a:ℂ)) a

theorem prefixMax_le {c : ℝ} :
    prefixMax y q ≤ c ↔ ∀ a : UnitClass q, |prefixSum y a| ≤ c := by
  simp only [prefixMax,maxNorm_le,Complex.norm_real,Real.norm_eq_abs]

theorem prefix_sharp (y : ℝ) (q : ℕ) :
    prefixMax y q ≤ sharpMax y q + sharpMax y 1 / φ q := by
  refine prefixMax_le.mpr fun a => ?_
  rw [prefix_eq]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_nonneg (φ_nn q)]
  exact add_le_add (Δ_le ..) (div_le_div_of_nonneg_right (Δ_le ..) (φ_nn q))

theorem sharp_prefix (y : ℝ) (q : ℕ) :
    sharpMax y q ≤ prefixMax y q + sharpMax y 1 / φ q := by
  refine sharpMax_le.mpr fun a => ?_
  rw [show Δ y a = prefixSum y a + Δ y (1:UnitClass 1) / φ q by
    rw [prefix_eq,sub_add_cancel]]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_of_nonneg (φ_nn q)]
  exact add_le_add (prefix_le ..) (div_le_div_of_nonneg_right (Δ_le ..) (φ_nn q))

theorem discrete_eq (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    discrete b L t a = Wsum b L t a - Wsum b L t (1 : UnitClass 1) / φ q := by
  rw [discrete,Wsum,Wsum,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp only [coeff,sample,primeTerm,mark_one,Complex.ofReal_one,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_div]
  ring

theorem sample_norm (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :
    ‖sample b L t n‖ = ‖W b L (n/X L)‖ := norm_Wt ..

theorem discrete_close (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ q : ℕ,
      |Dmax b L t q - discreteMax b L t q| ≤ 1 + (1 + Dmax b L t 1) / φ q := by
  filter_upwards [Wsum_close hb] with L hw t q
  have he (a : UnitClass q) :
      |‖D b L t a‖ - ‖discrete b L t a‖| ≤ 1+(1+Dmax b L t 1)/φ q := by
    have hu := hw t (1:UnitClass 1)
    rw [φ_one,Complex.ofReal_one,div_one,norm_sub_rev] at hu
    have h' := (norm_le_norm_sub_add _ _).trans (add_le_add hu (D_le ..))
    apply (abs_norm_sub_norm_le ..).trans
    rw [discrete_eq]
    refine norm_approx (hw t a) ?_
    rw [sub_sub_sub_cancel_left,← sub_div,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (φ_nn _)]
    exact div_le_div_of_nonneg_right h' (φ_nn _)
  rw [abs_le]
  constructor
  · obtain ⟨a,ha⟩ := maxNorm_eq (discrete (q:=q) b L t)
    rw [discreteMax,ha]
    exact (abs_le.mp (he a)).1.trans (sub_le_sub (D_le b L t a) le_rfl)
  · obtain ⟨a,ha⟩ := maxNorm_eq (D (q:=q) b L t)
    rw [Dmax,ha]
    exact (sub_le_sub_left (norm_le_maxNorm (discrete (q:=q) b L t) a) _).trans
      (abs_le.mp (he a)).2

end
end EHWindow
