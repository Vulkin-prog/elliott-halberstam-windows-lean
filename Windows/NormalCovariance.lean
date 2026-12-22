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

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # The covariance on the coefficient side -/

def innerPrime (S : Finset ℕ) (f g : ℕ → ℂ) := ∑ p ∈ S, f p * conj (g p)

def curve (b : ℝ) (L : ℕ) (t s : ℝ) :=
  (1-b) / (2*Real.sqrt (π*ν b)) * width L * Real.exp (-(ν b)*L*(t-s)^2/4)

def shortLead (b : ℝ) := front b*(1-b)*shortIntegral (2/ν b)

theorem shortLead_pos (hb : Admissible b) : 0 < shortLead b :=
  mul_pos (mul_pos (front_pos hb) (by linarith [hb.2])) (shortIntegral_pos _)

theorem innerPrime_eq (hb : Admissible b) (L : ℕ) (t s x y : ℝ) :
    innerPrime (primes x y) (gCoeff b L t) (gCoeff b L s) =
      (front b : ℂ)*gSum (2/ν b) b L (width L*(t-s)) x y := by
  simp only [innerPrime,gSum,coeff_product hb,mul_sum]

theorem sqrt_formula (ha : 0 < a) :
    a*√(2*π*(2/a)) = 2*√(π*a) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem curve_formula (hb : Admissible b) (L : ℕ) (t s : ℝ) :
    (front b : ℂ) * (↑((1-b)*width L) * (∫ x, normalTerm (2/ν b) (width L*(t-s)) x)) =
      (curve b L t s : ℂ) := by
  have ha := hb.ν_pos
  rw [(div_eq_iff twoπ_ne).mp (integral_normal (by positivity : 0 < 2/ν b) (width L*(t-s))),
    show twoπ = (↑(2*π:ℝ):ℂ) by simp [twoπ],← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  congr 1
  unfold bell curve front
  rw [show -(width L*(t-s))^2/(2*(2/ν b)) = -(ν b)*L*(t-s)^2/4 by
    rw [mul_pow,width_sq]; field_simp; ring]
  have hs := sqrt_formula ha
  have hπ := Real.pi_pos
  field_simp
  rw [show 2*π*(2/ν b) = 2^2*π/ν b by ring] at hs
  linear_combination -((1-b) * width L) * hs

theorem diff_frequency (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      |width L*(t-s)| ≤ (L:ℝ)^(B+2) := by
  filter_upwards [eventually_real 2,eventually_gt_atTop 0] with L hl hp t s ht hs
  rw [abs_mul,abs_of_nonneg (width_nn _),Real.rpow_add (by positivity),
    Real.rpow_two]
  refine (mul_le_mul (width_le hp) ((abs_sub ..).trans (add_le_add ht hs))
    (abs_nonneg _) (Nat.cast_nonneg _)).trans ?_
  have h := mul_le_mul_of_nonneg_left (show 2*L ≤ (L:ℝ)^2 by nlinarith)
    (show 0 ≤ (L:ℝ)^B by positivity)
  linarith

def covCost (b : ℝ) := front b*normalCost (2/ν b)

theorem covCost_pos (hb : Admissible b) : 0 < covCost b :=
  mul_pos (front_pos hb) (normalCost_pos _)

theorem prime_covariance (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖innerPrime (core b L) (gCoeff b L t) (gCoeff b L s) -
        (curve b L t s:ℂ)‖ ≤ covCost b := by
  have ha := hb.ν_pos
  filter_upwards [full_average (by positivity : 0 < 2/ν b) hb (B+2),diff_frequency B]
    with L h hL t s ht hs
  rw [core,innerPrime_eq hb,← curve_formula hb,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (front_pos hb)]
  exact mul_le_mul_of_nonneg_left (h _ (hL _ _ ht hs)) (front_pos hb).le

theorem prime_short (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      ‖innerPrime (brief b L) (gCoeff b L t) (gCoeff b L t) -
        (↑(shortLead b*width L):ℂ)‖ ≤ covCost b := by
  have ha := hb.ν_pos
  filter_upwards [short_average (by positivity : 0 < 2/ν b) hb] with L h t
  rw [brief,innerPrime_eq hb,sub_self,mul_zero,
    show shortLead b*width L = front b*((1-b)*width L*shortIntegral (2/ν b)) by
      unfold shortLead; ring,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (front_pos hb)]
  exact mul_le_mul_of_nonneg_left h (front_pos hb).le


end Mix

end
end EHWindow
