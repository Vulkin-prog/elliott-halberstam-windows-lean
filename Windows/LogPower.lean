module

public import Windows.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section


theorem power_beats_log {δ : ℝ} (hd : 0 < δ) (C A : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ A ≤ x^δ := by
  have he := ((isLittleO_log_rpow_rpow_atTop A hd).const_mul_left C).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [he,eventually_ge_atTop 0] with x hx h
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h δ)] at hx
  exact (le_abs_self _).trans hx

end
end EHWindow
