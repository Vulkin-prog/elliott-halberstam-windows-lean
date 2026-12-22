module

public import Windows.CompressionSteps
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

/-! # Summing the changes of block size -/

def budget (P : ℕ) := (106000+2120*primeCost)*Real.log (8*(P:ℝ))/P

theorem budget_step (h : 2 ≤ P) :
    budget (2*P) + 1060*primeCost*Real.log (4*(P:ℝ))/P ≤ budget P := by
  have hp : (0:ℝ)<P := by exact_mod_cast (show 0<P by omega)
  have hc : 0 ≤ Real.log (4*(P:ℝ)) := Real.log_nonneg (by
    linarith [show (2:ℝ) ≤ P by exact_mod_cast h])
  unfold budget
  push_cast
  apply le_of_mul_le_mul_right _ (show (0:ℝ)<2*P by positivity)
  rw [show 8*(2*(P:ℝ)) = 2*(8*(P:ℝ)) by ring,Real.log_mul (by norm_num) (by positivity),
    show 8*(P:ℝ) = 2*(4*(P:ℝ)) by ring,Real.log_mul (by norm_num) (by positivity)]
  field_simp
  linarith

theorem budget_final (h : Level Q M P (stepH Q P)) (hs : Q < ((2*P:ℕ):ℝ)^100)
    (f g : ℕ → ℂ) :
    ‖form M (bigK Q) f g - projForm Q M P f g‖ ≤ budget P * unitCost Q M f g := by
  have hp := h.pp
  have hl := Real.log_pos h.q
  have h₁ := Real.log_le_log h.qp hs.le
  rw [Real.log_pow] at h₁
  push_cast at h₁
  have h₂ : Real.log (2*(P:ℝ)) ≤ Real.log (8*P) :=
    Real.log_le_log (by positivity) (by linarith)
  have hh : 1060 * Real.log Q / P ≤ budget P := by
    have hc := mul_nonneg primeCost_nn (h.log_nn.trans h₂)
    apply div_le_div_of_nonneg_right _ hp.le
    linarith
  refine (lemma_11_1 h f g).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (unitCost_nn h.q.le M f g))
  unfold unitCost
  exact le_of_eq (by field_simp)

theorem telescope {P : ℕ} (h : Level Q (padded Q V) P (stepH Q P))
    (hf : PrimeSupported Q (padded Q V) f) (hg : PrimeSupported Q (padded Q V) g) :
    ‖form (padded Q V) (bigK Q) f g - projForm Q (padded Q V) P f g‖ ≤
      budget P * unitCost Q (padded Q V) f g := by
  by_cases hs : ((2*P:ℕ):ℝ)^100 ≤ Q
  · have h' := extended h hs
    have he := telescope h' hf hg
    let B := projForm Q (padded Q V) (2*P) f g
    rw [← sub_add_sub_cancel _ B (projForm Q (padded Q V) P f g)]
    exact (norm_add_le _ _).trans ((add_le_add he (projection_step h h' hf hg)).trans
      (by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (budget_step h.two) (unitCost_nn h.q.le _ _ _)))
  exact budget_final h (lt_of_not_ge hs) f g
termination_by ⌊Q⌋₊ - P
decreasing_by
  have he : 2*P ≤ ⌊Q⌋₊ := Nat.le_floor
    ((le_self_pow₀ (by exact_mod_cast (show 1 ≤ 2*P by have := h.two; omega))
      (by decide : 100≠0)).trans hs)
  have hp := h.two
  omega

theorem padded_prime_bound (h : Level Q (padded Q V) P (stepH Q P))
    (hf : PrimeSupported Q (padded Q V) f) (hg : PrimeSupported Q (padded Q V) g) :
    ‖form (padded Q V) (bigK Q) f g‖ ≤
      (budget P + 66*primeCost*Real.log (2*(P:ℝ)))*unitCost Q (padded Q V) f g := by
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (telescope h hf hg) (h.form_bound hf hg))

end Sieve

end
end EHWindow
