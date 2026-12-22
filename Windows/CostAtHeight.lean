module

public import Windows.SieveSteps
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

/-! # Cancellation of the logarithmic loss at each cut -/

def stepCost (b : ℝ) := 2*alsCost*coefficientCost b

theorem stepCost_pos (hb : Admissible b) : 0 < stepCost b :=
  mul_pos (mul_pos zero_lt_two alsCost_pos) (coefficientCost_pos hb)

def LocalEstimate (b : ℝ) (L : ℕ) :=
  ∀ (j : ℕ) (f g : ℕ → ℂ) (d : ℝ), 0 ≤ d →
    √(mass (cutAt b L j) f) * √(mass (cutAt b L j) g) ≤
      d * (coefficientCost b * width L) →
    ‖remainder (Q b L) (cutAt b L j) f g‖ ≤
      (j+3)*d*(stepCost b * Q b L ^ 2)

theorem local_estimate (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, LocalEstimate b L := by
  filter_upwards [(tends_Q hb).eventually bilinear_als,log_Q_lower hb,
    eventually_gt_atTop 0,fits hb] with L h hq hL hu j f g d hd he
  have hp := Q_pos b L
  have hl : 0 < Real.log (Q b L) := by
    have : (0:ℝ)<L := by positivity
    linarith
  have hr : 0 ≤ Real.log (2+capAt b L j/Q b L) :=
    Real.log_nonneg (by
      have hh := capAt_one hb L j
      linarith [div_nonneg (show 0 ≤ capAt b L j by linarith) hp.le])
  have hc := alsCost_pos
  have hc' := coefficientCost_pos hb
  have hw := width_nn L
  refine (h _ (capAt_one hb L j) ((capAt_le ..).trans hu) _ (cutAt_primes hL b j) f g).trans ?_
  rw [mul_assoc _ (√_)]
  refine (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (capAt_log hL b j) (by positivity)) hl.le)
    he (by positivity) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hl]
  unfold stepCost
  calc
    _ = (j+3)*d*(2*alsCost*coefficientCost b*Q b L^2) * (width L^2/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [width_sq]; linarith) (by positivity)

theorem first_estimate (hb : Admissible b) (h : GoodMass b L) (he : LocalEstimate b L)
    (hf : Controlled b L f) (hg : Controlled b L g) :
    ‖remainder (Q b L) (cutAt b L 0) f g‖ ≤ 3*(stepCost b * Q b L ^ 2) := by
  have hk := mul_nonneg (coefficientCost_pos hb).le (width_nn L)
  have he' := sqrt_product (d:=1) zero_le_one hk
    (x:=mass (cutAt b L 0) f) (by simpa using hf.mass hb h (cutAt_core b L 0))
    (hg.mass hb h (cutAt_core b L 0))
  simpa using he 0 f g 1 zero_le_one he'

theorem next_estimate (hb : Admissible b) (h : GoodMass b L) (he : LocalEstimate b L)
    (hf : Controlled b L f) (hg : Controlled b L g) (j : ℕ) :
    ‖remainder (Q b L) (cutAt b L (j+1)) f g - remainder (Q b L) (cutAt b L j) f g‖ ≤
      (j+4)*Real.exp (-(j:ℝ))*(2*(stepCost b * Q b L ^ 2)) := by
  have hk := mul_nonneg (coefficientCost_pos hb).le (width_nn L)
  have hd := (Real.exp_pos (-(j:ℝ))).le
  have he₁ := sqrt_product hd hk (new_mass hf hb h j) (hg.mass hb h (cutAt_core b L (j+1)))
  have he₂ := sqrt_product hd hk (new_mass hg hb h j)
    ((hf.masked (cutAt b L j)).mass hb h (cutAt_core b L (j+1)))
  rw [mul_comm (√_) (√_)] at he₂
  rw [remainder_diff _ (cutAt_mono b L j)]
  refine (norm_add_le ..).trans ((add_le_add (he _ _ _ _ hd he₁) (he _ _ _ _ hd he₂)).trans_eq ?_)
  push_cast
  ring


end Mix

end
end EHWindow
