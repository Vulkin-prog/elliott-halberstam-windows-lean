module

public import Windows.AbelComparison
public import Windows.SharpBridge
public import Mathlib.NumberTheory.Chebyshev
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

/-! # The prime number input, uniformly in both endpoints -/

def logPrime (n : ℕ) : ℂ := if n.Prime then (Real.log n:ℂ) else 0

def primes (x y : ℝ) := (Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime

theorem mem_primes (hx : 0 ≤ x) (hy : 0 ≤ y) :
    p ∈ primes x y ↔ p.Prime ∧ (p:ℝ) ∈ Set.Ioc x y := by
  rw [primes,mem_filter,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hy,and_comm,Set.mem_Ioc]

theorem prime_prefix (x : ℝ) : partialSum logPrime x = (Chebyshev.theta x:ℂ) := by
  simp only [Chebyshev.theta_eq_sum_Icc,Complex.ofReal_sum,sum_filter,partialSum,logPrime,
    apply_ite Complex.ofReal, Complex.ofReal_zero]

theorem psi_one (x : ℝ) : Chebyshev.psi x - x = Δ x (1 : UnitClass 1) := by
  rw [Chebyshev.psi_eq_sum_Icc,show Icc 0 ⌊x⌋₊ = insert 0 (moduli x) by
    ext n
    simp only [mem_insert,moduli,mem_Icc]
    omega, sum_insert (show 0 ∉ moduli x by simp [mem_moduli])]
  simp [Δ,φ]

theorem psi_bound :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ Set.Icc 1 X, |Chebyshev.psi x - x| ≤ 2*X^(0.6:ℝ) := by
  filter_upwards [uniform_sharp (by norm_num : (1:ℝ)/2 < 0.6),eventually_ge_atTop (1:ℝ)]
    with X h hx x hu
  rw [psi_one]
  refine (Δ_le ..).trans (h 1 ?_ x (by linarith [hu.1]) hu.2)
  exact mem_moduli.mpr ⟨one_pos,by rw [Nat.cast_one]; exact one_le_pow₀ hx⟩

theorem powers_bound :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ Set.Icc 1 X,
      |Chebyshev.psi x - Chebyshev.theta x| ≤ 2*X^(0.6:ℝ) := by
  filter_upwards [power_beats_log (by norm_num : (0:ℝ) < 0.1) 1 1]
    with X h x hu
  rw [one_mul,Real.rpow_one] at h
  have hp : 0 < x := by linarith [hu.1]
  have hX := hp.trans_le hu.2
  apply (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hu.1).trans
  rw [mul_assoc,Real.sqrt_eq_rpow,show (0.6:ℝ) = 1/2+0.1 by norm_num,Real.rpow_add hX]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (Real.rpow_le_rpow hp.le hu.2 (by norm_num)) ((Real.log_le_log hp hu.2).trans h)
    (Real.log_nonneg hu.1) (by positivity)) zero_le_two

theorem pnt_bound :
    ∀ᶠ X : ℝ in atTop, ∀ x ∈ Set.Icc 1 X,
      ‖partialSum logPrime x - x‖ ≤ 4*X^(0.6:ℝ) := by
  filter_upwards [psi_bound,powers_bound] with X h₁ h₂ x hx
  rw [prime_prefix,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (Chebyshev.psi x) _).trans ?_
  rw [abs_sub_comm (Chebyshev.theta _)]
  linarith [h₁ x hx,h₂ x hx]


end Mix

end
end EHWindow
