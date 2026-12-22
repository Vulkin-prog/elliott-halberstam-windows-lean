module

public import Windows.ErrorNorm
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

/-! # The bound with both prime ranges included -/

def highPart (Q : ℝ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Prime ∧ large Q n then f n else 0

theorem highPart_supported (Q : ℝ) (M : ℕ) (f : ℕ → ℂ) :
    PrimeSupported Q M (highPart Q f) := by
  intro n _ hn
  by_contra he
  exact hn (ite_eq_right he)

theorem highPart_len (Q : ℝ) (M : ℕ) (f : ℕ → ℂ) : len M (highPart Q f) ≤ len M f := by
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun n _ => ?_
  unfold highPart
  split
  · exact le_rfl
  · simp

theorem upper_form (Q : ℝ) (M : ℕ) (f g : ℕ → ℂ) :
    form M (upperK Q) f g = form M (bigK Q) (highPart Q f) (highPart Q g) := by
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  by_cases hm : m.Prime ∧ large Q m
  · by_cases hn : n.Prime ∧ large Q n <;> simp only [upperK,highPart,hm,hn] <;> simp
  simp [upperK,highPart,hm]

def alsCost := mainCost+2

theorem alsCost_pos : 0 < alsCost := by unfold alsCost; linarith [mainCost_pos]

theorem log_ratio (hq : 0 < Q) (hv : 0 ≤ V) : 1 ≤ 2*Real.log (2+V/Q) := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ 2+V/Q from le_add_of_nonneg_right (by positivity))
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

theorem prime_operator :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1.001:ℝ) →
      OpBound (padded Q V) (primeK Q)
        (alsCost * Q^2 * Real.log (2+V/Q) / Real.log Q) := by
  filter_upwards [padded_sieve,error_small,eventually_gt_atTop (1:ℝ)]
    with Q h₁ h₂ hq V hv hu f g
  let M := padded Q V
  have hh := log_ratio (by linarith : 0 < Q) (by linarith : 0 ≤ V)
  have hl : 0 ≤ Real.log (2+V/Q) := by linarith
  have hc := mainCost_pos
  have hd := Real.log_pos hq
  have hf := len_nn M f
  have hg := len_nn M g
  have he : ‖form M (upperK Q) f g‖ ≤ mainCost*Real.log (2+V/Q)*unitCost Q M f g := by
    rw [upper_form]
    refine (h₁ V hv hu _ _ (highPart_supported Q M f) (highPart_supported Q M g)).trans ?_
    have hf' := len_nn M (highPart Q f)
    have hg' := len_nn M (highPart Q g)
    unfold unitCost
    gcongr <;> exact highPart_len ..
  have hh' : ‖form M (errorK Q) f g‖ ≤ 2*Real.log (2+V/Q)*unitCost Q M f g :=
    (h₂ V hv hu f g).trans (le_mul_of_one_le_left (unitCost_nn hq.le M f g) hh)
  rw [show primeK Q = errorK Q + upperK Q by rw [errorK,sub_add_cancel],form_add]
  refine (norm_add_le ..).trans ((add_le_add hh' he).trans_eq ?_)
  unfold unitCost alsCost M
  ring


end Sieve

end
end EHWindow
