module

public import Windows.NormalCovariance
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

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # A common envelope for the Gaussian sums

Exponential moments control all the upper tails simultaneously. -/

def broad (b : ℝ) (L p : ℕ) :=
  densityTerm L p * Real.exp (-(1/ν b/2)*z b L p^2)

def envelope (b : ℝ) (L p : ℕ) :=
  front b*Real.exp (2*ν b)*broad b L p

def coefficientCost (b : ℝ) :=
  front b*Real.exp (2*ν b) *
    (normalCost (1/ν b) + ‖∫ r, normalTerm (1/ν b) 0 r‖)

theorem coefficientCost_pos (hb : Admissible b) : 0 < coefficientCost b :=
  mul_pos (mul_pos (front_pos hb) (Real.exp_pos _))
    (add_pos_of_pos_of_nonneg (normalCost_pos _) (norm_nonneg _))

theorem densityTerm_nn (L p : ℕ) : 0 ≤ densityTerm L p := by
  unfold densityTerm
  positivity

theorem broad_nn (b : ℝ) (L p : ℕ) : 0 ≤ broad b L p :=
  mul_nonneg (densityTerm_nn ..) (Real.exp_pos _).le

theorem envelope_nn (hb : Admissible b) (L p : ℕ) : 0 ≤ envelope b L p :=
  mul_nonneg (mul_pos (front_pos hb) (Real.exp_pos _)).le (broad_nn ..)

theorem broad_sum (b : ℝ) (L : ℕ) :
    ∑ p ∈ core b L, broad b L p = ‖gSum (1/ν b) b L 0 (lo b L) (hi b L)‖ := by
  have he : gSum (1/ν b) b L 0 (lo b L) (hi b L) = ↑(∑ p ∈ core b L, broad b L p) := by
    simp only [core,broad,gSum,normalTerm_zero,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg
    (fun p _ => broad_nn ..))]

theorem envelope_sum (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∑ p ∈ core b L, envelope b L p ≤ coefficientCost b * width L := by
  have ha := hb.ν_pos
  filter_upwards [full_average (by positivity : 0 < 1/ν b) hb 0,eventually_gt_atTop 0]
    with L h hL
  have hh := h 0 (by simp)
  unfold coefficientCost envelope
  rw [← mul_sum,broad_sum,mul_assoc _ (_ + _),add_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (front_pos hb) (Real.exp_pos _)).le
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    (hh.trans (le_mul_of_one_le_right (normalCost_pos _).le (one_le_width hL))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by linarith [hb.2]) (width_nn L)),mul_comm _ (width L)]
  nlinarith [mul_nonneg (width_nn L) (norm_nonneg (∫ r, normalTerm (1/ν b) 0 r)),
    mul_nonneg hb.1.le (mul_nonneg (width_nn L) (norm_nonneg (∫ r, normalTerm (1/ν b) 0 r)))]

theorem exp_compare (ha : 0 < a) (hx : u ≤ |x|) :
    Real.exp (-(2/a/2)*x^2) ≤
      Real.exp (-u)^2 * (Real.exp (2*a)*Real.exp (-(1/a/2)*x^2)) := by
  rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  apply le_of_mul_le_mul_left _ ha
  field_simp
  nlinarith [sq_nonneg (|x|-2*a),sq_abs x]

theorem coeff_envelope (hb : Admissible b) (L p : ℕ) (t : ℝ)
    (hu : u ≤ |z b L p|) :
    ‖gCoeff b L t p‖^2 ≤ Real.exp (-u)^2 * envelope b L p := by
  rw [coeff_mass hb]
  refine (mul_le_mul_of_nonneg_left (exp_compare hb.ν_pos hu)
    (mul_nonneg (front_pos hb).le (densityTerm_nn L p))).trans_eq ?_
  unfold envelope broad
  ring


end Mix

end
end EHWindow
