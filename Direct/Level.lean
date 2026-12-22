module

public import Windows.CentreTest
import Direct.Sharp
import LeanLab.PNTPort.BV.FromSW
import LeanLab.PNTPort.PsiChi.SiegelWalfisz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Classical distribution below exponent one half

Only the statement about sharp maxima crosses this interface.
The large-conductor theorem and Siegel–Walfisz are both proved.
-/

theorem max_below_half (hθ : θ < 1/2) : MaxLevel θ :=
  max_of_BV (LeanLab.PNTPort.BVMax.bombieriVinogradovMax_of
    (LeanLab.PNTPort.BV.bombieriVinogradov_of_siegelWalfisz
      LeanLab.PNTPort.PsiChi.siegelWalfisz)) hθ

theorem point_below_half (hθ : θ < 1/2) : PointLevel θ :=
  max_implies_point (max_below_half hθ)

theorem maximal_one (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, y ∈ Set.Icc 0 x →
      sharpMax y 1 ≤ x * Real.log x ^ (-A) := by
  filter_upwards [max_below_half (by norm_num : (0:ℝ) < 1/2) A hA] with x hx y hy
  simpa only [Real.rpow_zero,moduli_one,sum_singleton] using hx (fun _ => y) (fun _ _ => hy)

end
end EHWindow.Direct
