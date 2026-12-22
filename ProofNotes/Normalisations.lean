module

public import Windows.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

variable {b : ℝ}

/-! The two scales in §1 and the variance in §3 come from differentiating
the same function. We work with a quotient for the logarithmic derivative
so that no choice of branch of the complex logarithm is needed. -/

private def slopeC (b : ℝ) (s : ℂ) : ℂ :=
  (π:ℂ)*h b*Complex.cos (π*s)/den b s

private def driftC (b : ℝ) (s : ℂ) : ℂ := -slopeC b s - b

private theorem denom' (b : ℝ) (z : ℂ) :
    HasDerivAt (den b) ((π:ℂ)*h b*Complex.cos (π*z)) z := by
  apply ((((hasDerivAt_id' z).const_mul (π:ℂ)).csin.const_mul (h b : ℂ)).const_add 1).congr_deriv
  ring

private theorem driftC_real (b σ : ℝ) : driftC b σ = (drift b σ : ℂ) := by
  simp [driftC,slopeC,den_real,drift,slope]

private theorem driftC_deriv (hb : Admissible b) (σ : ℝ) :
    HasDerivAt (driftC b) (variance b σ : ℂ) σ := by
  have hn : den b (σ:ℂ) ≠ 0 := by
    rw [den_real]
    exact Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'
  have hc := (((hasDerivAt_id' (σ:ℂ)).const_mul (π:ℂ)).ccos.const_mul
    ((π:ℂ)*h b)).fun_div (denom' b σ) hn
  apply (hc.neg.sub_const (b:ℂ)).congr_deriv
  rw [den_real]
  unfold variance slope
  push_cast
  rw [den_real] at hn
  field_simp
  ring

private theorem transform_deriv {z : ℂ} (hn : den b z ≠ 0) (L : ℕ) :
    HasDerivAt (F b L) ((L:ℂ) * driftC b z * F b L z) z := by
  let A (w : ℂ) := Complex.exp (b * (1-w)) / den b w
  have ha : HasDerivAt A (driftC b z * A z) z := by
    apply ((((hasDerivAt_id' z).const_sub 1).const_mul (b:ℂ)).cexp.fun_div
      (denom' b z) hn).congr_deriv
    unfold A driftC slopeC
    field_simp
    ring
  apply (ha.fun_pow L).congr_deriv
  change (L:ℂ) * A z ^ (L - 1) * (driftC b z * A z) =
    (L:ℂ) * driftC b z * A z ^ L
  cases L with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one,pow_succ]; ring

/-- The drift gives the exact first logarithmic derivative on the real axis. -/
theorem first_at (hb : Admissible b) (L : ℕ) (σ : ℝ) :
    HasDerivAt (F b L) ((L:ℂ) * drift b σ * F b L σ) σ := by
  rw [← driftC_real]
  apply transform_deriv
  rw [den_real]
  exact Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'

/-- The second logarithmic derivative is exactly the variance times L. -/
theorem second_at (hb : Admissible b) (L : ℕ) (σ : ℝ) :
    HasDerivAt (deriv (F b L))
      (((L:ℂ)*variance b σ + ((L:ℂ)*drift b σ)^2) * F b L σ) σ := by
  have hc := ((driftC_deriv hb σ).const_mul (L:ℂ)).fun_mul (first_at hb L σ)
  have hn : den b (σ:ℂ) ≠ 0 := by
    rw [den_real]
    exact Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'
  refine (hc.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [driftC_real]
    ring
  · filter_upwards [(denom' b σ).continuousAt.eventually_ne hn] with z hz
    exact (transform_deriv hz L).deriv

theorem derivative_at_one (hb : Admissible b) (L : ℕ) :
    HasDerivAt (F b L) ((d b:ℂ)*L) 1 := by
  simpa [mul_comm] using first_at hb L 1

theorem derivative_at_half (hb : Admissible b) (L : ℕ) :
    HasDerivAt (F b L) (-(b:ℂ)*L) (1/2) := by
  have hd := first_at hb L (1/2)
  rw [drift_half,Complex.ofReal_neg,show ((1/2:ℝ):ℂ) = 1/2 by norm_num,F_half,mul_one,
    mul_comm] at hd
  exact hd

/-- The separation in the logarithms of the two integer scales in §2. -/
theorem distance_of_scales (b : ℝ) (L : ℕ) :
    Real.log (Y b L) - Real.log (R b L) = π*h b * L := by
  rw [log_Y,log_R,d]
  ring

end
end EHWindow.Short
