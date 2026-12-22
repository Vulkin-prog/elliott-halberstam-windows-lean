module

public import Windows.Weight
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

/-! # Common parametrization of the three vertical lines -/

def Axis (σ : ℝ) : Prop := σ = 0 ∨ σ = 1/2 ∨ σ = 1
def D0 (b σ : ℝ) := 1 + h b * Real.sin (π*σ)
def slope (b σ : ℝ) := π*h b * Real.cos (π*σ) / D0 b σ
def drift (b σ : ℝ) := -slope b σ - b
def variance (b σ : ℝ) := slope b σ ^ 2 + h b * π^2 * Real.sin (π*σ) / D0 b σ
def amp (b : ℝ) (L : ℕ) (σ : ℝ) := if σ = 0 then X L ^ b else 1
def gain (σ : ℝ) : ℕ := if σ = 1/2 then 2 else 1

/-- The factor left over after removing the constant and linear terms. -/
def wave (b σ : ℝ) (z : ℂ) :=
  D0 b σ * Complex.exp (slope b σ * z) / den b (σ+z)

def gauss (b σ : ℝ) (z : ℂ) := Complex.exp ((variance b σ : ℂ) * z^2/2)

variable {σ b : ℝ}
theorem axis_zero : Axis 0 := Or.inl rfl
theorem axis_half : Axis (1/2) := Or.inr (Or.inl rfl)
theorem axis_one : Axis 1 := Or.inr (Or.inr rfl)

theorem Axis.mem (hσ : Axis σ) : 0 ≤ σ ∧ σ ≤ 1 := by
  rcases hσ with rfl|rfl|rfl <;> norm_num

theorem Axis.safe (hσ : Axis σ) : Safe σ := safe_core hσ.mem.1 hσ.mem.2

theorem D0_pos (hb : Admissible b) (σ : ℝ) : 0 < D0 b σ := by
  have hh := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (π*σ)) hb.h_pos.le
  unfold D0
  linarith [hb.h_lt]

theorem D0_le (hb : Admissible b) (σ : ℝ) : D0 b σ ≤ 2 := by
  have hh := mul_le_mul_of_nonneg_left (Real.sin_le_one (π*σ)) hb.h_pos.le
  unfold D0
  linarith [hb.h_lt]

theorem den_real (b σ : ℝ) : den b σ = (D0 b σ : ℂ) := by
  simp [den,D0]

theorem D0_half (b : ℝ) : D0 b (1/2) = Real.exp (b/2) := by
  rw [D0,show π*(1/2)=π/2 by ring,Real.sin_pi_div_two,mul_one,h]
  ring

@[simp] theorem drift_zero (b : ℝ) : drift b 0 = -π*h b-b := by
  simp [drift,slope,D0]

@[simp] theorem drift_half (b : ℝ) : drift b (1/2) = -b := by
  rw [drift,slope,show π*(1/2)=π/2 by ring,Real.cos_pi_div_two]
  simp

@[simp] theorem drift_one (b : ℝ) : drift b 1 = d b := by
  simp [d,drift,slope,D0]

@[simp] theorem variance_zero (b : ℝ) : variance b 0 = π^2*h b^2 := by
  simp [variance,slope,D0,mul_pow]

@[simp] theorem variance_half (b : ℝ) : variance b (1/2) = ν b := by
  rw [variance,slope,D0,show π*(1/2)=π/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp [ν,mul_comm]

@[simp] theorem variance_one (b : ℝ) : variance b 1 = π^2*h b^2 := by
  simp [variance,slope,D0,mul_pow]

theorem variance_pos (hb : Admissible b) (hσ : Axis σ) : 0 < variance b σ := by
  have := hb.h_pos
  rcases hσ with rfl|rfl|rfl
  · rw [variance_zero]; positivity
  · rw [variance_half]; exact hb.ν_pos
  · rw [variance_one]; positivity

theorem amp_pos (b : ℝ) (L : ℕ) (σ : ℝ) : 0 < amp b L σ := by
  unfold amp
  split
  · exact Real.rpow_pos_of_pos (X_pos _) _
  · exact one_pos

theorem amp_eq (hσ : Axis σ) (b : ℝ) (L : ℕ) :
    amp b L σ = (Real.exp (b*(1-σ)) / D0 b σ)^L := by
  rcases hσ with rfl|rfl|rfl
  · simp [amp,D0,exp_scale,← Real.exp_natCast_mul,mul_comm]
  · rw [D0_half,show b*(1-1/2) = b/2 by ring,div_self (Real.exp_pos _).ne']
    norm_num [amp]
  · simp [amp,D0]

theorem wave_zero (hb : Admissible b) (σ : ℝ) : wave b σ 0 = 1 := by
  simp [wave,den_real,(D0_pos hb σ).ne']

theorem F_wave (hb : Admissible b) (hσ : Axis σ) (L : ℕ) (z : ℂ) :
    F b L (σ+z) = amp b L σ *
      Complex.exp ((L:ℂ)*drift b σ*z) * wave b σ z ^ L := by
  have he : Complex.exp (b*(1-((σ:ℂ)+z))) =
      Complex.exp (b*(1-(σ:ℂ))) * Complex.exp (drift b σ*z) * Complex.exp (slope b σ*z) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    unfold drift
    push_cast
    congr 1
    ring
  have hD : (D0 b σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'
  rw [F,he,amp_eq hσ,Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_exp,
    Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,mul_assoc (L:ℂ),
    Complex.exp_natCast_mul,← mul_pow,← mul_pow,wave]
  unfold den
  congr 1
  rw [div_mul_eq_mul_div,div_mul_div_comm]
  field_simp

theorem wave_norm (hb : Admissible b) (σ : ℝ) (z : ℂ) :
    ‖wave b σ z‖ = D0 b σ * Real.exp (slope b σ * z.re) / ‖den b (σ+z)‖ := by
  simp [wave,Complex.norm_exp,abs_of_pos (D0_pos hb σ)]

theorem gauss_imag (b σ u : ℝ) :
    gauss b σ (u*I) = ↑(Real.exp (-variance b σ * u^2 / 2)) := by
  rw [gauss,mul_pow,Complex.I_sq,Complex.ofReal_exp]
  push_cast
  congr 1
  ring

end
end EHWindow
