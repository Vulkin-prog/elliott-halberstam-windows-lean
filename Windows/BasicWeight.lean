module

public import Windows.Profiles
public import Windows.Cut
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
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}


/-! # Uniform and off-centre estimates for the arithmetic sums -/

variable {σ v : ℝ}

theorem one_le_width (hL : 0 < L) : 1 ≤ width L := by
  have hh : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  nlinarith [width_sq L,width_nn L]

theorem width_le (hL : 0 < L) : width L ≤ L := by
  nlinarith [width_sq L,one_le_width hL]

theorem uniform_profile (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ v : ℝ, ‖iteratedDeriv k (profile b L σ) v‖ ≤ L*amp b L σ := by
  obtain ⟨C,hC,h⟩ := profiles hb hσ 0 k
  filter_upwards [h,eventually_real C,eventually_gt_atTop 0] with L hl hL hp v
  have ha := amp_pos b L σ
  have he := hl v
  rw [pow_zero,div_one] at he
  exact he.trans ((div_le_self (by positivity) (one_le_pow₀ (one_le_width hp))).trans
    (mul_le_mul_of_nonneg_right hL ha.le))

theorem W_zero (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℝ, ‖W b L y‖ ≤ L*X L^b := by
  filter_upwards [uniform_profile hb axis_zero 0] with L hl y
  simpa only [iteratedDeriv_zero,profile_zero,W,amp,ite_true] using hl (Real.log y)

def argX (L n : ℕ) := Real.log (n / X L)

theorem argX_eq (L : ℕ) (hn : 0 < n) : argX L n = Real.log n - L := by
  rw [argX,Real.log_div (by positivity) (X_pos _).ne',log_X]

theorem argX_exp (L : ℕ) (hn : 0 < n) : Real.exp (argX L n) = n/X L :=
  Real.exp_log (div_pos (by positivity) (X_pos _))

theorem W_eq_profile (b : ℝ) (L : ℕ) (hn : 0 < n) :
    ‖W b L (n/X L)‖ = X L / n * ‖profile b L 1 (argX L n)‖ := by
  rw [norm_profile,one_mul,argX_exp _ hn,← mul_assoc,div_mul_div_comm,mul_comm (X L),
    div_self (mul_ne_zero (by positivity) (X_pos L).ne'),one_mul]
  rfl

theorem W_one (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ {n : ℕ}, 0 < n → ‖W b L (n/X L)‖ ≤ X L / n * L := by
  filter_upwards [uniform_profile hb axis_one 0] with L hl n hn
  rw [W_eq_profile _ _ hn]
  exact mul_le_mul_of_nonneg_left (by simpa [amp] using hl (argX L n))
    (div_nonneg (X_pos _).le (by positivity))

theorem absorb_constant (c k : ℝ) :
    ∀ᶠ L : ℕ in atTop, c * (L:ℝ)^k ≤ (L:ℝ)^(k+1) := by
  filter_upwards [eventually_gt_atTop 0,eventually_real c] with L hl hc
  rw [Real.rpow_add_one (by positivity), mul_comm c]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem absorb_sum (k m : ℝ) :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)^k + (L:ℝ)^m ≤ (L:ℝ)^(max k m + 1) := by
  simpa using absorb_two 1 k m (by norm_num)

theorem scale_sum {x y U k m : ℝ} (hu : 0 ≤ U) (hx : x ≤ U * (L:ℝ)^k)
    (hy : y ≤ U * (L:ℝ)^m) (hz : (L:ℝ)^k + (L:ℝ)^m ≤ (L:ℝ)^(max k m + 1)) :
    x + y ≤ U * (L:ℝ)^(max k m + 1) := by
  apply (add_le_add hx hy).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hz hu

theorem norm_approx {x y z : ℂ} {a c : ℝ} (hx : ‖x-y‖ ≤ a) (hy : ‖y-z‖ ≤ c) :
    ‖x-z‖ ≤ a+c := (norm_sub_le_norm_sub_add_norm_sub x y z).trans (add_le_add hx hy)

end
end EHWindow
