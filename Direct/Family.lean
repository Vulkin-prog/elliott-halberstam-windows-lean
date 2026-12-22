module

public import Direct.WeightedSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open Complex (I)
open scoped ArithmeticFunction
open Sieve Mix
variable {b t a u x y U V σ A B C D : ℝ} {q n L j k : ℕ} {χ : DC q}
variable {S J : Finset ℕ} {F G : Family} {f : ℕ → ℂ}


/-! # Reciprocal-totient norm and its triangle inequality -/

def vector (S : Finset ℕ) : Family →+ EuclideanSpace ℂ ↥(S.sigma prim) where
  toFun F := WithLp.toLp 2 fun i => valAt F i.val / (Real.sqrt (φ i.val.1):ℂ)
  map_zero' := by ext i; simp [valAt]
  map_add' F G := by ext i; simp [valAt,add_div]

theorem vector_sq (S : Finset ℕ) (F : Family) :
    ‖vector S F‖^2 = measure S F := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ i : ↥(S.sigma prim), ‖valAt F i.val/(Real.sqrt (φ i.val.1):ℂ)‖^2 = _
  rw [sum_coe_sort (S.sigma prim) (fun i => ‖valAt F i/(Real.sqrt (φ i.1):ℂ)‖^2),sum_sigma]
  simp only [measure,valAt,sum_div,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (φ_nn _)]

theorem vector_norm (S : Finset ℕ) (F : Family) :
    ‖vector S F‖ = Real.sqrt (measure S F) := by
  rw [← vector_sq,Real.sqrt_sq (norm_nonneg _)]

theorem measure_sum (S J : Finset ℕ) (H : ℕ → Family) :
    Real.sqrt (measure S (∑ j ∈ J, H j)) ≤ ∑ j ∈ J, Real.sqrt (measure S (H j)) := by
  simp only [← vector_norm,map_sum]
  exact norm_sum_le ..

theorem measure_add (S : Finset ℕ) (F G : Family) :
    measure S (F+G) ≤ 2*(measure S F+measure S G) := by
  simp only [← vector_sq,map_add]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    (by nlinarith [sq_nonneg (‖vector S F‖-‖vector S G‖)])


end
end EHWindow.Direct
