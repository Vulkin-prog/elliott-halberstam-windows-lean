module

public import Windows.MassMargins
public import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction

namespace Mix

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # Replacing a weighted sum by an integral

Both endpoints are arbitrary reals. The sum uses the interval open on
the left, closed on the right, with no error from endpoint rounding. -/

variable {F : ℝ → ℂ} {g : ℕ → ℂ}

def partialSum (g : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Icc 0 ⌊x⌋₊, g n

theorem ibp (hu : x ≤ y) (hd : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ F t)
    (hi : IntegrableOn (deriv F) (Set.Icc x y)) :
    ∫ t in x..y, F t =
      F y*y - F x*x - ∫ t in x..y, deriv F t*t := by
  have he (t : ℝ) (_ : t ∈ Set.uIcc x y) :
      HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have h (t) (ht : t ∈ Set.uIcc x y) : HasDerivAt F (deriv F t) t := by
    rw [Set.uIcc_of_le hu] at ht
    exact (hd t ht).hasDerivAt
  simpa only [mul_one] using intervalIntegral.integral_mul_deriv_eq_deriv_mul
    h he ((intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hi)
    (intervalIntegrable_const (c:=(1:ℂ)))

theorem abel_identity (hx : 0 ≤ x) (hu : x ≤ y)
    (hd : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ F t)
    (hi : IntegrableOn (deriv F) (Set.Icc x y)) (g : ℕ → ℂ) :
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F n * g n) - (∫ t in x..y, F t) =
      F y * (partialSum g y - y) - F x * (partialSum g x - x) -
        ∫ t in x..y, deriv F t * (partialSum g t - t) := by
  have h₁ : IntervalIntegrable (fun t => deriv F t * partialSum g t) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr (integrableOn_mul_sum_Icc g hx hi)
  have h₂ : IntervalIntegrable (fun t => deriv F t * (t:ℂ)) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr
      (hi.mul_continuousOn (by fun_prop) isCompact_Icc)
  rw [sum_mul_eq_sub_sub_integral_mul g hx hu hd hi,ibp hu hd hi]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_of_le hu
    (f:=fun t => deriv F t * partialSum g t)]
  unfold partialSum
  ring

theorem abel_comparison (hx : 0 ≤ x) (hu : x ≤ y)
    (hd : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ F t)
    (hi : IntegrableOn (deriv F) (Set.Icc x y))
    (hf : ∀ t ∈ Set.Icc x y, ‖F t‖ ≤ C)
    (hf' : ∀ t ∈ Set.Icc x y, ‖deriv F t‖ ≤ D)
    (hg : ∀ t ∈ Set.Icc x y, ‖partialSum g t - t‖ ≤ B) :
    ‖(∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, F n * g n) - (∫ t in x..y, F t)‖ ≤
      C*B+C*B+D*B*(y-x) := by
  have he (t) (ht : t ∈ Set.Icc x y) : ‖F t * (partialSum g t - t)‖ ≤ C*B := by
    rw [norm_mul]
    exact mul_le_mul (hf _ ht) (hg _ ht) (norm_nonneg _) ((norm_nonneg _).trans (hf _ ht))
  rw [abel_identity hx hu hd hi]
  refine (norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans
    (add_le_add (he y (Set.right_mem_Icc.mpr hu)) (he x (Set.left_mem_Icc.mpr hu)))) ?_)
  rw [← abs_of_nonneg (sub_nonneg.mpr hu)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [Set.uIoc_of_le hu]
  intro t ht
  have ht' := Set.Ioc_subset_Icc_self ht
  rw [norm_mul]
  exact mul_le_mul (hf' _ ht') (hg _ ht') (norm_nonneg _)
    ((norm_nonneg _).trans (hf' _ ht'))


end Mix

end
end EHWindow
