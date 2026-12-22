module

public import Windows.NormalChange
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

/-! # A single integrable majorant for the linear term and the omitted tails -/

def firstAbs (a r : ℝ) := |r| * Real.exp (-(a/2)*r^2)
def firstMoment (a : ℝ) := ∫ r, firstAbs a r

theorem firstAbs_nn (a r : ℝ) : 0 ≤ firstAbs a r := by unfold firstAbs; positivity

theorem firstMoment_nn (a : ℝ) : 0 ≤ firstMoment a :=
  integral_nonneg (firstAbs_nn a)

theorem firstAbs_int (ha : 0 < a) : Integrable (firstAbs a) := by
  unfold firstAbs
  simpa only [abs_mul,abs_of_pos (Real.exp_pos _)] using
    (integrable_mul_exp_neg_mul_sq (half_pos ha)).abs

theorem linear_term (ha : 0 < a) (w : ℝ) (hu : u ≤ v) :
    ‖∫ r in u..v, (r:ℂ)*normalTerm a w r‖ ≤ firstMoment a := by
  rw [intervalIntegral.integral_of_le hu]
  refine (norm_integral_le_integral_norm ..).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_normalTerm]
  exact setIntegral_le_integral (firstAbs_int ha) (Eventually.of_forall (firstAbs_nn a))

theorem outside (hr : x ∉ Set.Ioc (-radius L) (radius L)) :
    width L ≤ 10000*|x| := by
  have hh : ¬(-radius L < x ∧ x ≤ radius L) := hr
  unfold radius at hh
  by_cases hx : width L ≤ 10000*|x|
  · exact hx
  exact False.elim (hh (by constructor <;> linarith [le_abs_self x,neg_le_abs x]))

theorem tail (ha : 0 < a) (w : ℝ) (L : ℕ) :
    width L * ‖(∫ r in -radius L..radius L, normalTerm a w r) -
      (∫ r, normalTerm a w r)‖ ≤ 10000 * firstMoment a := by
  have h₀ : -radius L ≤ radius L := by unfold radius; linarith [width_nn L]
  let S := Set.Ioc (-radius L) (radius L)
  have he : MeasurableSet S := measurableSet_Ioc
  rw [intervalIntegral.integral_of_le h₀,← integral_add_compl he (normal_int ha w),
    sub_add_cancel_left,norm_neg]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm ..) (width_nn L)).trans ?_
  rw [← integral_const_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s:=Sᶜ) (firstAbs_int ha)
      (Eventually.of_forall (firstAbs_nn a))) (by norm_num : (0:ℝ) ≤ 10000))
  rw [← integral_const_mul]
  refine integral_mono_ae (((normal_int ha w).norm.const_mul (width L)).integrableOn)
    (((firstAbs_int ha).const_mul 10000).integrableOn) ?_
  filter_upwards [ae_restrict_mem he.compl] with r hr
  simp only [norm_normalTerm,firstAbs,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (outside hr) (Real.exp_pos _).le


end Mix

end
end EHWindow
