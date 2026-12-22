module

public import Windows.Ladder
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

/-! # Bounds for the compressed form and the transition between levels -/

def projFactor (Q : ℝ) (P : ℕ) := primeCost * (Real.log (2*(P:ℝ)) / Real.log Q)

def projForm (Q : ℝ) (M P : ℕ) (f g : ℕ → ℂ) :=
  form M (bigK Q) (projectP P (stepH Q P) f) (projectP P (stepH Q P) g)

def unitCost (Q : ℝ) (M : ℕ) (f g : ℕ → ℂ) :=
  Q^2/Real.log Q * len M f * len M g

theorem unitCost_nn (hq : 1 ≤ Q) (M : ℕ) (f g : ℕ → ℂ) : 0 ≤ unitCost Q M f g :=
  mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (Real.log_nonneg hq)) (len_nn ..)) (len_nn ..)

theorem primeCost_nn : 0 ≤ primeCost := mul_nonneg (by norm_num) ztwo_nn

namespace Level
variable (h : Level Q M P H)
include h

theorem log_nn : 0 ≤ Real.log (2*(P:ℝ)) := Real.log_nonneg (by linarith [h.preal])

theorem factor_nn : 0 ≤ projFactor Q P :=
  mul_nonneg primeCost_nn (div_nonneg h.log_nn (Real.log_pos h.q).le)

theorem projection_len (hf : PrimeSupported Q M f) :
    len M (projectP P H f) ≤ √(projFactor Q P)*len M f := by
  rw [len,len,← Real.sqrt_mul h.factor_nn]
  exact Real.sqrt_le_sqrt (lemma_11_2 h hf)

theorem form_bound (hf : PrimeSupported Q M f) (hg : PrimeSupported Q M g) :
    ‖form M (bigK Q) (projectP P H f) (projectP P H g)‖ ≤
      66*primeCost*Real.log (2*(P:ℝ))*unitCost Q M f g := by
  apply (bigK_op h.qp h.mp h.M_le _ _).trans
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.projection_len hf)
    (by positivity : 0 ≤ 66*Q^2)) (h.projection_len hg)
      (len_nn ..) (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (len_nn ..)))).trans_eq ?_
  calc
    _ = 66*Q^2*(√(projFactor Q P))^2*len M f*len M g := by ring
    _ = _ := by rw [Real.sq_sqrt h.factor_nn]; unfold projFactor unitCost; ring

end Level

theorem projection_step (h : Level Q M P (stepH Q P))
    (h' : Level Q M (2*P) (stepH Q (2*P)))
    (hf : PrimeSupported Q M f) (hg : PrimeSupported Q M g) :
    ‖projForm Q M (2*P) f g - projForm Q M P f g‖ ≤
      (1060*primeCost*Real.log (4*(P:ℝ))/P) * unitCost Q M f g := by
  have he : projFactor Q P ≤ projFactor Q (2*P) := by
    have hc := primeCost_nn
    have hl := Real.log_pos h.q
    have hp := h.pp
    unfold projFactor
    gcongr
    omega
  have hl (z) (hz : PrimeSupported Q M z) :
      len M (projectP P (stepH Q P) z) ≤ √(projFactor Q (2*P))*len M z :=
    (h.projection_len hz).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (len_nn ..))
  have hd := finer h.two h.qp.le
  refine (compression_diff h (nested_zero (cap_mono P) hd f) (nested_zero (cap_mono P) hd g)
    (h'.projection_len hf) (hl _ hf) (h'.projection_len hg) (hl _ hg)).trans_eq ?_
  calc
    _ = 1060*Q^2/P*(√(projFactor Q (2*P)))^2*len M f*len M g := by ring
    _ = _ := by
      rw [Real.sq_sqrt h'.factor_nn]
      unfold projFactor unitCost
      push_cast
      rw [show 2*(2*(P:ℝ)) = 4*(P:ℝ) by ring]
      ring

end Sieve

end
end EHWindow
