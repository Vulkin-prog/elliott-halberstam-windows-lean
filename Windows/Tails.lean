module

public import Windows.Denominator
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-! # Tail estimates without differentiating a logarithm -/

variable {b u v : ℝ} {s : ℂ} {L : ℕ}

theorem sinh_step (u : ℝ) (hv : 0 ≤ v) :
    Real.sinh u * Real.exp v ≤ Real.sinh (u+v) := by
  have hc : Real.sinh u ≤ Real.cosh u := by
    linarith [Real.cosh_sub_sinh u,Real.exp_pos (-u)]
  rw [← Real.cosh_add_sinh,Real.sinh_add,mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hc (Real.sinh_nonneg_iff.mpr hv)) _

theorem h_sinh_large (hb : Admissible b) (hu : T b ≤ |u|) :
    4 * Real.exp (π*(|u|-T b)) ≤ h b * |Real.sinh (π*u)| := by
  have hs := sinh_step (π*T b) (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu))
  rw [show π*T b+π*(|u|-T b)=π*|u| by ring,sinh_T] at hs
  rw [Real.abs_sinh,abs_mul,abs_of_pos Real.pi_pos]
  have h := mul_le_mul_of_nonneg_left hs hb.h_pos.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hb.h_pos.ne'] at h

theorem den_large (hb : Admissible b) (hu : T b ≤ |s.im|) :
    3 * Real.exp (π*(|s.im|-T b)) ≤ ‖den b s‖ := by
  have hs : |Real.sinh (π*s.im)| ≤ ‖Complex.sin (π*s)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,norm_sin_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have he := (h_sinh_large hb hu).trans (mul_le_mul_of_nonneg_left hs hb.h_pos.le)
  have hf : h b * ‖Complex.sin (π*s)‖ ≤ ‖den b s‖ + 1 := by
    have := norm_sub_le (den b s) 1
    rw [den,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.h_pos,
      norm_one] at this
    exact this
  linarith [Real.one_le_exp_iff.mpr (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu))]

theorem den_large_core (hb : Admissible b) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (hu : T b ≤ |s.im|) : 4 * Real.exp (π*(|s.im|-T b)) ≤ ‖den b s‖ := by
  refine (h_sinh_large hb hu).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [mul_pow,sq_abs,← mul_pow]
  exact (le_add_of_nonneg_left zero_le_one).trans (den_core_sq hb h₀ h₁)

theorem exp_b_le (hb : Admissible b) : Real.exp (b+1) ≤ 4 := by
  have he : Real.exp b = (1+h b)^2 := by
    unfold h
    rw [show 1+(Real.exp (b/2)-1) = Real.exp (b/2) by ring, sq,← Real.exp_add,add_halves]
  rw [Real.exp_add, he]
  exact (mul_le_mul (pow_le_pow_left₀ (by linarith [hb.h_pos] : 0 ≤ 1+h b)
    (show 1+h b ≤ 8/7 by linarith [hb.h_lt]) 2)
    Real.exp_one_lt_three.le (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem F_tail (hb : Admissible b) (L : ℕ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (hu : T b ≤ |s.im|) :
    ‖F b L s‖ ≤ (X L)⁻¹ * Real.exp (-(L:ℝ)*(|s.im|-T b)) := by
  let v := |s.im| - T b
  have hv : 0 ≤ v := sub_nonneg.mpr hu
  have he : ‖base b s‖ ≤ Real.exp (-(1+v)) := by
    rw [norm_base,Real.exp_neg,div_le_iff₀ (zero_lt_one.trans_le (den_core hb h₀ h₁)),
      ← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _),← Real.exp_add]
    refine le_trans ?_ (den_large_core hb h₀ h₁ hu)
    calc
      _ ≤ Real.exp (b+1 + π*v) := Real.exp_le_exp.mpr (by nlinarith [hb.1,Real.pi_gt_three])
      _ ≤ _ := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right (exp_b_le hb) (Real.exp_pos _).le
  rw [F_base,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) he _).trans_eq ?_
  rw [← Real.exp_natCast_mul,X,← Real.exp_neg,← Real.exp_add]
  unfold v
  congr 1
  ring

theorem F_tail_wide (hb : Admissible b) (hL : 0 < L) (hs : Safe s.re)
    (hu : T b ≤ |s.im|) : ‖F b L s‖ ≤ Real.exp (T b - |s.im|) := by
  have hn := den_large hb hu
  have he : ‖base b s‖ ≤ Real.exp (T b - |s.im|) := by
    have hb' : b*(1-s.re) ≤ 1 := by nlinarith [hb.1,hb.2,hs.1]
    rw [norm_base,div_le_iff₀ (by linarith [den_ge_half hb hs] : 0 < ‖den b s‖)]
    refine (Real.exp_le_exp.mpr hb').trans (Real.exp_one_lt_three.le.trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
    rw [mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp_iff.mpr
      (by nlinarith [Real.pi_gt_three]))
  rw [F_base,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) he L).trans ?_
  simpa only [pow_one] using pow_le_pow_of_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu)) (show 1 ≤ L from hL)

theorem F_decay (hb : Admissible b) (hL : 0 < L) (hs : Safe s.re) :
    ‖F b L s‖ ≤ 6^L * Real.exp (T b) * Real.exp (-|s.im|) := by
  rw [mul_assoc, ← Real.exp_add,← sub_eq_add_neg]
  rcases le_total (T b) |s.im| with hu|hu
  · exact (F_tail_wide hb hL hs hu).trans (le_mul_of_one_le_left
      (Real.exp_pos _).le (one_le_pow₀ (by norm_num)))
  · have hb' : b*(1-s.re) ≤ 1 := by nlinarith [hb.1,hb.2,hs.1]
    have he : ‖base b s‖ ≤ 6 := by
      rw [norm_base,div_le_iff₀ (by linarith [den_ge_half hb hs] : 0 < ‖den b s‖)]
      linarith [Real.exp_le_exp.mpr hb',Real.exp_one_lt_three,den_ge_half hb hs]
    rw [F_base,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hu)))

end
end EHWindow
