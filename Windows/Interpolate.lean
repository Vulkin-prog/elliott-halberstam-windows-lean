module

public import Windows.Kernels
public import Windows.Scales
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open Complex (I)
variable {M i j L : ℕ} {a z : ℂ} {x y C K : ℝ}


variable {f : ℕ → ℂ}

/-- Interpolate the M supplied values by a finite polynomial in z and its conjugate. -/
def interpolate (M : ℕ) (f : ℕ → ℂ) (z : ℂ) :=
  ∑ m ∈ range M, f m * cardWeight M z (node M m)

theorem interpolate_bound (hp : 0 < M) (hz : ‖z‖ = 1)
    (hf : ∀ m ∈ range M, ‖f m‖ ≤ C) :
    ‖interpolate M f z‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  conv_rhs => rw [← mul_one C,← cardWeight_mass hp hz,mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cardWeight_nn ..)]
  exact mul_le_mul_of_nonneg_right (hf m hm) (cardWeight_nn ..)

theorem chord_average (hp : 0 < M) (hz : ‖z‖ = 1) :
    ∑ m ∈ range M, cardWeight M z (node M m) * ‖z-node M m‖ ≤ 2 / Real.sqrt M := by
  apply le_of_sq_le_sq _ (by positivity)
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul (range M)
    (f:=fun m => cardWeight M z (node M m))
    (g:=fun m => cardWeight M z (node M m) * ‖z-node M m‖^2)
    (r:=fun m => cardWeight M z (node M m) * ‖z-node M m‖)
    (fun m _ => cardWeight_nn ..) (fun m _ => mul_nonneg (cardWeight_nn ..) (sq_nonneg _))
    (fun m _ => le_of_eq (by ring))
  rw [cardWeight_mass hp hz,one_mul] at he
  rw [div_pow,Real.sq_sqrt (by positivity),show (2:ℝ)^2=4 by norm_num]
  exact he.trans (cardWeight_chord hp hz)

theorem interpolate_close (hp : 0 < M) (hz : ‖z‖ = 1)
    (hK : 0 ≤ K) (h : ∀ m ∈ range M, ‖f m - a‖ ≤ K * ‖z-node M m‖) :
    ‖interpolate M f z - a‖ ≤ K * (2/Real.sqrt M) := by
  have he : interpolate M f z - a =
      ∑ m ∈ range M, (f m-a)*cardWeight M z (node M m) := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,interpolate,← Complex.ofReal_sum,
      cardWeight_mass hp hz,Complex.ofReal_one,mul_one]
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (chord_average hp hz) hK))
  rw [mul_sum]
  refine sum_le_sum fun m hm => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cardWeight_nn ..),
    mul_comm (cardWeight ..),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h m hm) (cardWeight_nn ..)

/-- Retaining both indices avoids a separate regrouping by the signed frequency. -/
def trigCoeff (M : ℕ) (f : ℕ → ℂ) (i j : ℕ) :=
  (∑ m ∈ range M, f m * mode (node M m) j i)/(M:ℂ)^2

theorem trigCoeff_le (hp : 0 < M) (hC : 0 ≤ C) (hf : ∀ m ∈ range M, ‖f m‖ ≤ C)
    (i j : ℕ) : ‖trigCoeff M f i j‖ ≤ C := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hp
  rw [trigCoeff,norm_div,norm_pow,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => C) ?_).trans ?_)
  · intro m h
    rw [norm_mul,mode_norm (node_norm hp m),mul_one]
    exact hf _ h
  · rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC

theorem interpolate_eq (M : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    interpolate M f z = ∑ i ∈ range M, ∑ j ∈ range M, trigCoeff M f i j * mode z i j := by
  unfold interpolate cardWeight
  simp only [Complex.ofReal_div,geom_sq]
  simp only [Complex.ofReal_pow,Complex.ofReal_natCast]
  unfold trigCoeff
  simp only [div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun m _ => ?_
  ring

end
end EHWindow
