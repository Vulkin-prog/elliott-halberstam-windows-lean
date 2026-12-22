module

public import Windows.CostAtHeight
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

/-! # Summing the increments with one telescoping series -/

def pot (j : ℕ) := 2*((j:ℝ)+5)*Real.exp (-j)

theorem pot_nonneg (j : ℕ) : 0 ≤ pot j := by unfold pot; positivity

theorem pot_step (j : ℕ) :
    (j+4)*Real.exp (-(j:ℝ)) + pot (j+1) ≤ pot j := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le zero_lt_two (by linarith [Real.add_one_le_exp 1])
  unfold pot
  push_cast
  rw [neg_add,Real.exp_add]
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*((j:ℝ)+1+5)*Real.exp (-(j:ℝ)) by positivity)
  linarith

theorem telescope_bound {F : ℕ → ℂ} (hC : 0 ≤ C)
    (hi : ‖F 0‖ ≤ 3*C) (h : ∀ j : ℕ,
      ‖F (j+1)-F j‖ ≤ (j+4)*Real.exp (-(j:ℝ))*(2*C)) (n : ℕ) :
    ‖F n‖ ≤ 23*C := by
  have he (j : ℕ) : ‖F j‖+pot j*(2*C) ≤ 23*C := by
    induction j with
    | zero =>
      have hh : pot 0 = 10 := by norm_num [pot]
      rw [hh]
      linarith
    | succ j ih =>
      have hh := (norm_le_norm_sub_add (F (j+1)) (F j)).trans (add_le_add (h j) le_rfl)
      linarith [mul_le_mul_of_nonneg_right (pot_step j) (show 0 ≤ 2*C by positivity)]
  exact (le_add_of_nonneg_right (mul_nonneg (pot_nonneg n)
    (show 0 ≤ 2*C by positivity))).trans (he n)

theorem als_controlled (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
        Sieve.diag (Q b L) (core b L) f g‖ ≤
        23*(stepCost b * Q b L ^ 2) := by
  filter_upwards [envelope_sum hb,local_estimate hb,eventually_gt_atTop 0]
    with L h he hL f g hf hg
  have hh := telescope_bound (F:=fun j => remainder (Q b L) (cutAt b L j) f g)
    (mul_nonneg (stepCost_pos hb).le (sq_nonneg _))
    (first_estimate hb h he hf hg) (next_estimate hb h he hf hg) L
  rw [cutAt_last hL] at hh
  exact hh


end Mix

end
end EHWindow
