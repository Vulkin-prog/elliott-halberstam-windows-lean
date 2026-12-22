module

public import Windows.NormalCoeff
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

/-! # Phase and normalization of the exact coefficients -/

def rotation (b : ℝ) (L : ℕ) (t : ℝ) := cis (b*L*t)

def exactCoeff (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :=
  rotation b L t * primeTerm b L t n / (root L:ℂ)

def amplitude (b : ℝ) (L n : ℕ) :=
  (width L : ℂ)*profile b L (1/2) (argX L n)

def factor (L n : ℕ) := Λ n/(width L * Real.sqrt n)

def gaussianCoeff (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :=
  (factor L n:ℂ) * (bell (ν b) (z b L n):ℂ) * cis (t*height b L n)

theorem exact_norm (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :
    ‖exactCoeff b L t n‖ = Λ n * ‖W b L (n/X L)‖ / root L := by
  rw [exactCoeff,rotation,norm_div,norm_mul,cis_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (root_pos L),primeTerm_norm]

theorem height_eq (hL : 0 < L) (hn : 0 < n) (b : ℝ) :
    height b L n = b*L+argX L n := by
  rw [height,z,mul_div_cancel₀ _ (width_pos hL).ne',argX_eq L hn]
  ring

theorem amplitude_approx (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, 0 < n →
      ‖amplitude b L n - (bell (ν b) (z b L n):ℂ)‖ ≤ C/L := by
  obtain ⟨C,hC,h⟩ := central_profile hb axis_half
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L he hL n hn
  have hh : central b L (1/2) (z b L n) = argX L n := by
    rw [central,drift_half,mul_comm (z b L n),← height,height_eq hL hn]
    ring
  simpa only [hh,variance_half,amp,show (1:ℝ)/2 ≠ 0 by norm_num,ite_false,Complex.ofReal_one,
    div_one,gain,ite_true,width_sq,amplitude] using he (z b L n)

theorem half_profile (b : ℝ) (L : ℕ) (hn : 0 < n) :
    profile b L (1/2) (argX L n) =
      (↑(Real.sqrt n / root L):ℂ)*W b L (n/X L) := by
  have he : Real.exp (1/2 * argX L n) = Real.sqrt n / root L := by
    rw [mul_comm,argX,← Real.rpow_def_of_pos (div_pos (by positivity : 0 < (n:ℝ)) (X_pos L)),
      ← Real.sqrt_eq_rpow,Real.sqrt_div (by positivity)]
    rfl
  rw [profile,he,argX_exp _ hn]

theorem exact_eq (hL : 0 < L) (hn : 0 < n) (b t : ℝ) :
    exactCoeff b L t n = (factor L n:ℂ) * amplitude b L n * cis (t*height b L n) := by
  have hv : cis (t*argX L n) = Complex.exp (-(t*I)*Real.log (n/X L)) := by
    unfold cis argX
    push_cast
    ring_nf
  rw [exactCoeff,rotation,primeTerm,Wt,amplitude,half_profile _ _ hn,
    height_eq hL hn,mul_add,mul_comm t (b*L),cis_add,hv]
  have hw : (width L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (width_pos hL).ne'
  have hp : (↑(Real.sqrt n):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold factor
  push_cast
  field_simp

theorem factor_nn (L n : ℕ) : 0 ≤ factor L n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (width_nn L) (Real.sqrt_nonneg _))

theorem factor_sq (L n : ℕ) : factor L n ^ 2 = Λ n ^2/(L*(n:ℝ)) := by
  rw [factor,div_pow,mul_pow,width_sq,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem gaussian_prime (hp : p.Prime) (b : ℝ) (L : ℕ) (t : ℝ) :
    gaussianCoeff b L t p = gCoeff b L t p := by
  rw [gaussianCoeff,factor,ArithmeticFunction.vonMangoldt_apply_prime hp,gCoeff,base,
    Complex.ofReal_mul]


end Mix

end
end EHWindow
