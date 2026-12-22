module

public import Windows.Scales
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Geometry of the Mellin denominator -/

open Complex (I)

def den (b : ℝ) (s : ℂ) := 1 + h b * Complex.sin (π*s)
def base (b : ℝ) (s : ℂ) := Complex.exp (b * (1-s)) / den b s

/-- A slightly larger strip than the one used in §3. -/
def Safe (σ : ℝ) : Prop := -(1/16) ≤ σ ∧ σ ≤ 1 + 1/16

variable {b σ u : ℝ} {s : ℂ}

theorem F_base (b : ℝ) (L : ℕ) (s : ℂ) : F b L s = base b s ^ L := rfl
theorem norm_base (b : ℝ) (s : ℂ) :
    ‖base b s‖ = Real.exp (b*(1-s.re)) / ‖den b s‖ := by
  simp [base,Complex.norm_exp]

theorem sin_parts (s : ℂ) :
    (Complex.sin (π*s)).re = Real.sin (π*s.re) * Real.cosh (π*s.im) ∧
    (Complex.sin (π*s)).im = Real.cos (π*s.re) * Real.sinh (π*s.im) := by
  rw [Complex.sin_eq]
  simp only [← Complex.ofReal_cosh,← Complex.ofReal_sinh,← Complex.ofReal_sin,← Complex.ofReal_cos]
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    mul_one,sub_zero,add_zero,zero_add,and_self]

theorem norm_sin_sq (s : ℂ) :
    ‖Complex.sin (π*s)‖^2 = Real.sin (π*s.re)^2 + Real.sinh (π*s.im)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,(sin_parts s).1,(sin_parts s).2,
    ←sq,←sq, mul_pow,mul_pow,Real.cosh_sq,Real.cos_sq']
  ring

theorem den_sq (b : ℝ) (s : ℂ) :
    ‖den b s‖^2 = 1 + 2*h b*Real.sin (π*s.re)*Real.cosh (π*s.im) +
      h b^2 * (Real.sin (π*s.re)^2 + Real.sinh (π*s.im)^2) := by
  rw [← norm_sin_sq,show 2*h b*Real.sin (π*s.re)*Real.cosh (π*s.im) =
      2*h b*(Complex.sin (π*s)).re by rw [(sin_parts s).1]; ring]
  simp [den,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem den_completed (b : ℝ) (s : ℂ) :
    ‖den b s‖^2 = (h b * Real.cosh (π*s.im) + Real.sin (π*s.re))^2 +
      (1-(h b)^2)*(1-Real.sin (π*s.re)^2) := by
  rw [den_sq,Real.sinh_sq]
  ring

theorem sin_nonneg (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) : 0 ≤ Real.sin (π*σ) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h₀)
    (mul_le_of_le_one_right Real.pi_pos.le h₁)

theorem Safe.sin_lower (hσ : Safe σ) : -1/4 ≤ Real.sin (π*σ) := by
  have ha (x : ℝ) (hl : -(1/16) ≤ x) (hu : x ≤ 0) : -1/4 ≤ Real.sin (π*x) := by
    have := (abs_le.mp (Real.abs_sin_le_abs (x := π*x))).1
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hu)] at this
    nlinarith [Real.pi_pos,Real.pi_lt_d2]
  rcases le_total σ 0 with h|h
  · exact ha σ hσ.1 h
  rcases le_total σ 1 with h'|h'
  · linarith [sin_nonneg h h']
  · rw [← Real.sin_pi_sub,← mul_one_sub]
    exact ha _ (by linarith [hσ.2]) (by linarith)

theorem den_ge_half (hb : Admissible b) (hs : Safe s.re) : 1/2 ≤ ‖den b s‖ := by
  have h₀ := hb.h_pos
  have h₁ := hb.h_lt
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [den_sq]
  rcases le_total 0 (Real.sin (π*s.re)) with h|h
  · have := Real.cosh_pos (π*s.im)
    have h' := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀.le) h) this.le
    linarith [mul_nonneg (sq_nonneg (EHWindow.h b))
      (add_nonneg (sq_nonneg (Real.sin (π*s.re))) (sq_nonneg (Real.sinh (π*s.im))))]
  · rw [← den_sq,den_completed]
    have hsq : Real.sin (π*s.re)^2 ≤ (1/4:ℝ)^2 := by nlinarith [hs.sin_lower]
    have hsq' : (EHWindow.h b)^2 ≤ (1/7:ℝ)^2 := by nlinarith
    have := mul_le_mul (show (1:ℝ)/2 ≤ 1-(EHWindow.h b)^2 by linarith)
      (show (1:ℝ)/2 ≤ 1-Real.sin (π*s.re)^2 by linarith) (by norm_num) (by linarith)
    linarith [sq_nonneg (EHWindow.h b * Real.cosh (π*s.im) + Real.sin (π*s.re))]

theorem den_ne (hb : Admissible b) (hs : Safe s.re) : den b s ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [den_ge_half hb hs] : ‖den b s‖ ≠ 0)

theorem den_core_sq (hb : Admissible b) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    1 + (h b * Real.sinh (π*s.im))^2 ≤ ‖den b s‖^2 := by
  rw [den_sq,mul_pow]
  have h' := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb.h_pos.le)
    (sin_nonneg h₀ h₁)) (Real.cosh_pos (π*s.im)).le
  linarith [mul_nonneg (sq_nonneg (h b)) (sq_nonneg (Real.sin (π*s.re)))]

theorem den_core (hb : Admissible b) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    1 ≤ ‖den b s‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [den_core_sq hb h₀ h₁, sq_nonneg (h b * Real.sinh (π*s.im))]

theorem d_base (hb : Admissible b) (hs : Safe s.re) : DifferentiableAt ℂ (base b) s := by
  unfold base
  apply DifferentiableAt.div _ _ (den_ne hb hs)
  · fun_prop
  · unfold den; fun_prop

theorem d_F (hb : Admissible b) (L : ℕ) (hs : Safe s.re) :
    DifferentiableAt ℂ (F b L) s := by
  change DifferentiableAt ℂ (fun z => base b z ^ L) s
  have := d_base hb hs
  fun_prop

end
end EHWindow
