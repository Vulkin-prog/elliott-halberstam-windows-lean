module

public import Direct.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Zeta23 ThmE DirichletCharacter
variable {b t a u R C : ℝ} {q n L : ℕ} {χ : DC q} {s z : ℂ}
variable [NeZero q]


/-! # The transform on the line Re s = −1/25

The identity obtained by completing the square gives an elementary
rational lower bound on the denominator, uniform in the ordinate.
It is enough for the budget even at the largest admissible b. -/

theorem den_left (hb : Admissible b) (hs : s.re = left) : 49/50 ≤ ‖den b s‖ := by
  have hh : (h b)^2 ≤ (1/7:ℝ)^2 := pow_le_pow_left₀ hb.h_pos.le hb.h_lt.le _
  have hx : |Real.sin (π*s.re)| ≤ 13/100 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [hs,left,abs_mul,abs_of_pos Real.pi_pos,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/25)]
    linarith [Real.pi_lt_d2]
  have hy : Real.sin (π*s.re)^2 ≤ (13/100:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx _
  have hm := mul_le_mul (sub_le_sub_left hh 1) (sub_le_sub_left hy 1)
    (by norm_num : (0:ℝ) ≤ 1 - (13/100)^2)
    (by linarith : 0 ≤ 1 - h b ^ 2)
  have he := den_completed b s
  nlinarith [norm_nonneg (den b s),sq_nonneg (h b*Real.cosh (π*s.im)+Real.sin (π*s.re))]

theorem numerator (hb : Admissible b) : Real.exp ((1-b)*left) ≤ 49/50 := by
  rw [← neg_neg ((1-b)*left),Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  unfold left
  linarith [Real.add_one_le_exp (-((1-b)*(-(1/25)))),hb.2]

theorem central_bound (hb : Admissible b) (L : ℕ) (hs : s.re = left) :
    Real.exp (L * left)*‖F b L s‖ ≤ X L^b := by
  have hh : Real.exp left * ‖base b s‖ ≤ Real.exp b := by
    rw [norm_base,← mul_div_assoc,div_le_iff₀ (by linarith [den_left hb hs] : 0 < ‖den b s‖),
      ← Real.exp_add,hs,show left + b*(1-left) = b+(1-b)*left by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((numerator hb).trans (den_left hb hs)) (Real.exp_pos _).le
  rw [F_base,norm_pow,Real.exp_natCast_mul,← mul_pow,exp_scale,mul_comm b,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) hh _

theorem test_left (hb : Admissible b) (hL : 0 < L) (t u : ℝ) :
    ‖test b L t (line left u)‖ ≤
      X L ^ b * Real.exp (T b) * Real.exp (-|u-t|) := by
  rw [norm_test,line_re,line_shift_im,mul_assoc,← Real.exp_add,← sub_eq_add_neg]
  have hp := X_pos L
  rcases le_total (T b) |u-t| with h|h
  · have hs : Safe (line left (u-t)).re := by rw [line_re]; exact left_safe
    have hu := F_tail_wide hb hL hs (by rwa [line_im])
    rw [line_im] at hu
    have he : Real.exp (L*left) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num [left]))
    exact mul_le_mul (he.trans (Xb_one hb L)) hu (norm_nonneg _) (by positivity)
  · exact (central_bound hb L (line_re _ _)).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)))


end
end EHWindow.Direct
