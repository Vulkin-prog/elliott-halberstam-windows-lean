module

public import Windows.SquareErrors
public import Windows.LogPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {P r j ℓ : ℕ} {a U V : ℝ}
variable {q K : ℕ} {S T : Finset ℕ}
variable {A U₀ : Kernel} {f g : ℕ → ℂ} {C : ℝ}

/-! # The norm of the coprimality and small-prime error -/

def maxSize (Q : ℝ) := 2*Q^(1.001:ℝ)

theorem padded_size (hq : 1 ≤ Q) (hu : V ≤ Q^(1.001:ℝ)) :
    (padded Q V:ℝ) ≤ maxSize Q := by
  apply (padded_short hq V).trans
  exact mul_le_mul_of_nonneg_left (max_le
    (by simpa using Real.rpow_le_rpow_of_exponent_le hq (by norm_num : (1:ℝ) ≤ 1.001)) hu)
    zero_le_two

theorem price_asymptotic (hq : 1 ≤ Q) (hm : (M:ℝ) ≤ maxSize Q) :
    Q^(2/3:ℝ)*Q^2 + M*(Q/Q^(2/3:ℝ))^2 ≤ 3*Q^(8/3:ℝ) := by
  have hp : 0 < Q := by linarith
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (sq_nonneg _))).trans ?_
  unfold maxSize
  rw [← Real.rpow_two Q, ← Real.rpow_add hp,
    show Q/Q^(2/3:ℝ) = Q^(1-2/3:ℝ) by rw [Real.rpow_sub hp,Real.rpow_one],
    ← Real.rpow_mul_natCast hp.le, mul_assoc, ← Real.rpow_add hp]
  rw [show (2/3+2:ℝ) = 8/3 by norm_num]
  linarith [Real.rpow_le_rpow_of_exponent_le hq
    (by norm_num : (1.001+(1-2/3)*(↑(2:ℕ)):ℝ) ≤ 8/3)]

theorem log_size (hq : 2 ≤ Q) (hl : 1 ≤ Real.log Q) (hm : 1 ≤ M)
    (hu : (M:ℝ) ≤ maxSize Q) :
    1+Real.log M ≤ 4*Real.log Q := by
  have hp : 0 < Q := by linarith
  have hh := Real.log_le_log (by positivity) hu
  rw [maxSize,Real.log_mul (by norm_num) (by positivity),Real.log_rpow hp] at hh
  linarith [Real.log_le_log (by norm_num) hq]

theorem error_power :
    ∀ᶠ Q : ℝ in atTop, ∀ M : ℕ, 1 ≤ M → (M:ℝ) ≤ maxSize Q →
      OpBound M (errorK Q) (Q^(1.9:ℝ)) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    power_beats_log (by norm_num : (0:ℝ) < 1.9*(2:ℕ)-(8/3+1.001)) (8*3*2*4^4) (↑(4:ℕ))]
    with Q hq hl hs M hm hu
  have hp : 0 < Q := by linarith
  have he : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hm)
  apply hilbert_schmidt (by positivity)
  refine (error_squares hp M).trans ?_
  have h₁ := price_asymptotic (by linarith) hu
  have h₂ := pow_le_pow_left₀ (by linarith) (log_size hq hl hm hu) 4
  have h₃ := mul_le_mul hu h₂ (by positivity) (show 0 ≤ maxSize Q from
    by unfold maxSize; positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 8))
    h₃ (by positivity) (by positivity)).trans ?_
  rw [Real.rpow_natCast] at hs
  calc
    _ = (8*3*2*4^4 * Real.log Q^4)*Q^(8/3+1.001:ℝ) := by
      rw [Real.rpow_add hp]
      unfold maxSize
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by
      rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_mul_natCast hp.le])

theorem error_small :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1.001:ℝ) →
      OpBound (padded Q V) (errorK Q) (Q^2/Real.log Q) := by
  filter_upwards [error_power,eventually_gt_atTop (1:ℝ),
    power_beats_log (by norm_num : (0:ℝ) < 2-1.9) 1 1] with Q h hq hs V hv hu
  have hp : 0 < Q := by linarith
  have hm : 1 ≤ padded Q V := by
    exact_mod_cast (hv.trans ((le_max_right ..).trans (padded_long Q V)))
  refine (h _ hm (padded_size hq.le hu)).mono ?_
  rw [le_div_iff₀ (Real.log_pos hq)]
  rw [one_mul,Real.rpow_one] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by
    rw [← Real.rpow_add hp,add_sub_cancel,Real.rpow_two])


end Sieve

end
end EHWindow
