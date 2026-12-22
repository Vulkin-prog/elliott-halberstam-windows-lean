module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common scale, the frequency grid and the two normalisations -/

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-- The window parameter is fixed before the integer scale tends to infinity. -/
def Admissible (b : ℝ) : Prop := 0 < b ∧ b < 1 / 4

def X (L : ℕ) := Real.exp L
def R (b : ℝ) (L : ℕ) := X L ^ (1 - b)
def gap (L : ℕ) := (L : ℝ) ^ (1 / 3 : ℝ)
def Q (b : ℝ) (L : ℕ) := R b L * Real.exp (-gap L)
def h (b : ℝ) := Real.exp (b/2) - 1
def T (b : ℝ) := Real.arsinh (4 / h b) / π
def d (b : ℝ) := π * h b - b
def Y (b : ℝ) (L : ℕ) := X L ^ (1 + d b)
def ν (b : ℝ) := π ^ 2 * h b / (1 + h b)
def level (b : ℝ) := (1 - b) / (1 + d b)

def Grid (L : ℕ) (B : ℝ) : Finset ℝ :=
  (Icc (-⌊(L : ℝ) ^ (B+1)⌋₊ : ℤ) ⌊(L : ℝ) ^ (B+1)⌋₊).image fun j : ℤ => (j:ℝ) / L

/-- Mellin transform in (1.2). -/
def F (b : ℝ) (L : ℕ) (s : ℂ) : ℂ :=
  (Complex.exp (b * (1-s)) / (1 + h b * Complex.sin (π*s))) ^ L

variable {b : ℝ} {L : ℕ}

theorem X_pos (L : ℕ) : 0 < X L := Real.exp_pos _
theorem log_X (L : ℕ) : Real.log (X L) = L := Real.log_exp _
theorem R_pos (b : ℝ) (L : ℕ) : 0 < R b L := Real.rpow_pos_of_pos (X_pos _) _
theorem Q_pos (b : ℝ) (L : ℕ) : 0 < Q b L := mul_pos (R_pos _ _) (Real.exp_pos _)
theorem Y_pos (b : ℝ) (L : ℕ) : 0 < Y b L := Real.rpow_pos_of_pos (X_pos _) _

theorem h_lower (b : ℝ) : b/2 ≤ h b := by
  unfold h
  linarith [Real.add_one_le_exp (b/2)]

theorem Admissible.h_pos (hb : Admissible b) : 0 < h b :=
  lt_of_lt_of_le (half_pos hb.1) (h_lower b)

theorem Admissible.h_lt (hb : Admissible b) : h b < 1 / 7 := by
  have hx := Real.exp_bound_div_one_sub_of_interval (half_pos hb.1).le
    (by linarith [hb.2])
  have hy : 1 / (1-b/2) < 8/7 := by
    rw [div_lt_iff₀ (by linarith [hb.2] : 0 < 1-b/2)]
    linarith [hb.2]
  unfold h
  linarith

theorem Admissible.d_pos (hb : Admissible b) : 0 < d b := by
  unfold d
  nlinarith [Real.pi_gt_three, hb.h_pos, h_lower b, hb.1]

theorem Admissible.d_lt (hb : Admissible b) : d b < 1/2 := by
  unfold d
  nlinarith [Real.pi_lt_d2, hb.h_lt, hb.1, hb.h_pos]

theorem Admissible.ν_pos (hb : Admissible b) : 0 < ν b := by
  have := hb.h_pos
  unfold ν
  positivity

theorem Admissible.T_pos (hb : Admissible b) : 0 < T b :=
  div_pos (Real.arsinh_pos_iff.mpr (div_pos (by norm_num) hb.h_pos)) Real.pi_pos

theorem sinh_T (b : ℝ) : Real.sinh (π * T b) = 4 / h b := by
  unfold T
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.sinh_arsinh]

theorem exp_scale (s : ℝ) (L : ℕ) : X L ^ s = Real.exp (s * L) := by
  rw [Real.rpow_def_of_pos (X_pos _), log_X, mul_comm]

theorem log_R (b : ℝ) (L : ℕ) : Real.log (R b L) = (1-b) * L := by
  rw [R, exp_scale, Real.log_exp]

theorem log_Q (b : ℝ) (L : ℕ) : Real.log (Q b L) = (1-b) * L - gap L := by
  rw [Q, Real.log_mul (R_pos _ _).ne' (Real.exp_pos _).ne', log_R, Real.log_exp]
  rfl

theorem log_Y (b : ℝ) (L : ℕ) : Real.log (Y b L) = (1+d b) * L := by
  rw [Y, exp_scale, Real.log_exp]

theorem Q_budget (b : ℝ) (L : ℕ) : Q b L * X L ^ b = X L * Real.exp (-gap L) := by
  rw [Q, R, mul_right_comm, ← Real.rpow_add (X_pos _), sub_add_cancel, Real.rpow_one]

@[simp] theorem F_one (b : ℝ) (L : ℕ) : F b L 1 = 1 := by
  simp [F,Complex.sin_pi]

@[simp] theorem F_half (b : ℝ) (L : ℕ) : F b L (1/2) = 1 := by
  have h₁ : (1:ℂ) + h b = Complex.exp (b * (1-1/2:ℂ)) := by
    rw [show (b:ℂ) * (1-1/2:ℂ) = ↑(b/2) by push_cast; ring, ← Complex.ofReal_exp]
    unfold h
    push_cast
    ring
  rw [F, show (π:ℂ)*(1/2) = (π:ℂ)/2 by ring, Complex.sin_pi_div_two, mul_one, h₁,
    div_self (Complex.exp_ne_zero _),one_pow]

theorem mem_grid {B t : ℝ} :
    t ∈ Grid L B ↔ ∃ j : ℤ, |(j:ℝ)| ≤ (L:ℝ)^(B+1) ∧ (j:ℝ) / L = t := by
  simp only [Grid,mem_image,mem_Icc]
  refine exists_congr fun j => and_congr_left' ?_
  rw [← abs_le]
  have hx : 0 ≤ (L:ℝ)^(B+1) := by positivity
  rw [← Int.cast_abs, ← Int.le_floor, Int.natCast_floor_eq_floor hx]

theorem grid_bound {B t : ℝ} (hL : 0 < L) (ht : t ∈ Grid L B) : |t| ≤ (L:ℝ)^B := by
  obtain ⟨j,hj,rfl⟩ := mem_grid.mp ht
  have h₀ : 0 < (L:ℝ) := by positivity
  rwa [abs_div, abs_of_pos h₀, div_le_iff₀ h₀, ← Real.rpow_add_one h₀.ne']

theorem tendsto_level : Tendsto level (𝓝 0) (𝓝 1) := by
  have hm : ContinuousAt level 0 := by
    unfold level d h
    fun_prop (disch := norm_num)
  simpa [level, d, h] using hm.tendsto

end
end EHWindow
