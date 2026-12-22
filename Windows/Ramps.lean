module

public import Windows.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y u v w H A D : ℝ} {q n L : ℕ}


/-! # A sharp prefix, with two linear ramps

The lower ramp is linear in the logarithmic variable. The upper one is
linear in n/Y, to give the same absolute length for every moving endpoint,
including endpoints below the lower ramp. -/

def ramp (x : ℝ) := min (max x 0) 1

theorem ramp_mem (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

theorem ramp_zero (hx : x ≤ 0) : ramp x = 0 := by
  rw [ramp,max_eq_right hx,min_eq_left zero_le_one]

theorem ramp_one (hx : 1 ≤ x) : ramp x = 1 :=
  min_eq_right (hx.trans (le_max_left ..))

theorem cap_lip (x y c : ℝ) : |min x c - min y c| ≤ |x-y| := by
  have h := abs_max_sub_max_le_abs (-x) (-y) (-c)
  simpa only [max_neg_neg,neg_sub_neg,abs_sub_comm (min y c),abs_sub_comm y] using h

theorem ramp_lip (x y : ℝ) : |ramp x - ramp y| ≤ |x-y| :=
  (cap_lip ..).trans (abs_max_sub_max_le_abs ..)

def topRamp (H u w : ℝ) := ramp (H*(u-Real.exp (min w 2)))

def gate (L : ℕ) (H u w : ℝ) := ramp (w+width L) * topRamp H u w

theorem topRamp_lip (hH : 0 ≤ H) (u x y : ℝ) :
    |topRamp H u x - topRamp H u y| ≤ H*(9*|x-y|) := by
  apply (ramp_lip ..).trans
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg hH,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ((exp_lipschitz (min_le_right ..) (min_le_right ..)).trans
    (mul_le_mul_of_nonneg_left (cap_lip x y 2) (by norm_num))) hH

theorem gate_mem (L : ℕ) (H u w : ℝ) : 0 ≤ gate L H u w ∧ gate L H u w ≤ 1 :=
  ⟨mul_nonneg (ramp_mem ..).1 (ramp_mem ..).1, (mul_le_of_le_one_left
    (ramp_mem ..).1 (ramp_mem ..).2).trans (ramp_mem ..).2⟩

theorem gate_lip (hH : 1 ≤ H) (L : ℕ) (u x y : ℝ) :
    |gate L H u x - gate L H u y| ≤ 10*H*|x-y| := by
  have hp := zero_le_one.trans hH
  let r := fun w => ramp (w+width L)
  let p := topRamp H u
  have h₁ : |r x - r y| ≤ |x-y| := by
    simpa only [add_sub_add_right_eq_sub] using ramp_lip (x+width L) (y+width L)
  have he : |p x| ≤ 1 := by unfold p topRamp; rw [abs_of_nonneg (ramp_mem _).1]; exact (ramp_mem _).2
  have he' : |r y| ≤ 1 := by unfold r; rw [abs_of_nonneg (ramp_mem _).1]; exact (ramp_mem _).2
  rw [show gate L H u x - gate L H u y = (r x-r y)*p x + r y*(p x-p y) by
    unfold r p gate; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul h₁ he (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul he' (topRamp_lip hp u x y) (abs_nonneg _) zero_le_one)).trans
  nlinarith [abs_nonneg (x-y)]

theorem gate_lower (hw : w ≤ -width L) (H u : ℝ) : gate L H u w = 0 := by
  rw [gate,ramp_zero (by linarith : w+width L ≤ 0),zero_mul]

theorem gate_upper (hH : 0 ≤ H) (hu : u ≤ Real.exp 2)
    (hw : u ≤ Real.exp w) (L : ℕ) : gate L H u w = 0 := by
  have hh : u ≤ Real.exp (min w 2) := by
    rcases le_total w 2 with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  rw [gate,topRamp,ramp_zero (mul_nonpos_of_nonneg_of_nonpos hH
    (sub_nonpos.mpr hh)),mul_zero]

theorem gate_one (hH : 0 ≤ H) (hw : 1-width L ≤ w)
    (hu : 1 ≤ H*(u-Real.exp w)) : gate L H u w = 1 := by
  unfold gate topRamp
  rw [ramp_one (by linarith : 1 ≤ w+width L),
    ramp_one (hu.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (min_le_left w 2)) _) hH)),one_mul]

theorem gate_support (hl : 2 ≤ width L) (hH : 0 ≤ H) (hu : u ≤ Real.exp 2)
    (hw : gate L H u w ≠ 0) : inside L w := by
  have h₀ : -width L < w := lt_of_not_ge (fun h => hw (gate_lower h H u))
  have h₁ : w < 2 := lt_of_not_ge (fun h => hw (gate_upper hH hu
    (hu.trans (Real.exp_le_exp.mpr h)) L))
  exact ⟨abs_le.mpr ⟨h₀.le,h₁.le.trans hl⟩,h₁.le⟩

end
end EHWindow
