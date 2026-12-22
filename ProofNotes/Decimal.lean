module

public import ProofNotes.Pairs
public import Windows.Example
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section



/-! # Rational certificates at b = 1/100

Taylor remainder bounds suffice for every comparison below.
No decimal approximation to a real function is an assumption. -/
set_option maxHeartbeats 800000 in
private theorem small_h :
    0.00501252 ≤ h (1/100) ∧ h (1/100) ≤ 0.00501253 := by
  have hh := Real.exp_bound (by norm_num : |(1/100:ℝ)/2| ≤ 1) (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  unfold h
  norm_num
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

set_option maxHeartbeats 800000 in
private theorem edge_num :
    2.69123 ≤ Real.exp (1-1/100) ∧ Real.exp (1-1/100) ≤ 2.69124 := by
  have hh := Real.exp_bound (by norm_num : |(1-1/100:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  norm_num
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

set_option maxHeartbeats 800000 in
private theorem line_num :
    1.64049 ≤ Real.exp ((1-1/100)/2) ∧ Real.exp ((1-1/100)/2) ≤ 1.64050 := by
  have hh := Real.exp_bound (by norm_num : |((1-1/100)/2:ℝ)| ≤ 1) (by decide : 0 < 9)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  norm_num
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

set_option maxHeartbeats 800000 in
private theorem left_edge : Real.exp (π*2.197) < 995 := by
  have hh := Real.exp_bound (by norm_num : |(0.9021:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hm : Real.exp 0.9021 ≤ 2.4648 := by
    norm_num
    linarith [(abs_le.mp hh).2]
  have hx := Real.exp_lt_exp.mpr (show π*2.197 < (6:ℝ)+0.9021
    by linarith [Real.pi_lt_d6])
  rw [Real.exp_add,show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul] at hx
  have ha := mul_le_mul
    (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 6) hm (by positivity) (by norm_num)
  exact lt_trans (lt_of_lt_of_le hx ha) (by norm_num)

set_option maxHeartbeats 800000 in
private theorem right_edge : 997.3 < Real.exp (π*2.198) := by
  have hh := Real.exp_bound (by norm_num : |(0.9052:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hm : 2.4724 ≤ Real.exp 0.9052 := by
    norm_num
    linarith [(abs_le.mp hh).1]
  have hx := Real.exp_lt_exp.mpr (show (6:ℝ)+0.9052 < π*2.198
    by linarith [Real.pi_gt_d6])
  rw [Real.exp_add,show (6:ℝ) = (↑(6:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul] at hx
  have ha := mul_le_mul
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6) hm (by norm_num) (by positivity)
  exact lt_trans (by norm_num) (lt_of_le_of_lt ha hx)

set_option maxHeartbeats 800000 in
private theorem left_line : Real.exp (π*1.764) < 255.2 := by
  have hh := Real.exp_bound (by norm_num : |(0.5418:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hm : Real.exp 0.5418 ≤ 1.7192 := by
    norm_num
    linarith [(abs_le.mp hh).2]
  have hx := Real.exp_lt_exp.mpr (show π*1.764 < (5:ℝ)+0.5418
    by linarith [Real.pi_lt_d6])
  rw [Real.exp_add,show (5:ℝ) = (↑(5:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul] at hx
  have ha := mul_le_mul
    (pow_le_pow_left₀ (by positivity) Real.exp_one_lt_d9.le 5) hm (by positivity) (by norm_num)
  exact lt_trans (lt_of_lt_of_le hx ha) (by norm_num)

set_option maxHeartbeats 800000 in
private theorem right_line : 255.8 < Real.exp (π*1.765) := by
  have hh := Real.exp_bound (by norm_num : |(0.5449:ℝ)| ≤ 1) (by decide : 0 < 10)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hm : 1.7244 ≤ Real.exp 0.5449 := by
    norm_num
    linarith [(abs_le.mp hh).1]
  have hx := Real.exp_lt_exp.mpr (show (5:ℝ)+0.5449 < π*1.765
    by linarith [Real.pi_gt_d6])
  rw [Real.exp_add,show (5:ℝ) = (↑(5:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul] at hx
  have ha := mul_le_mul
    (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5) hm (by norm_num) (by positivity)
  exact lt_trans (by norm_num) (lt_of_le_of_lt ha hx)



private theorem back {v : ℝ} (hv : 3 ≤ v) : Real.exp (-v) < 0.1 := by
  rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  have he := Real.exp_le_exp.mpr hv
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul] at he
  linarith [(pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3).trans he]

theorem edge_decimal : 2.197 < edge (1/100) ∧ edge (1/100) < 2.198 := by
  have hd : 0 < h (1/100) := by linarith [small_h.1]
  have h₀ : 498 < √(Real.exp (1-1/100)^2-1)/h (1/100) := by
    rw [lt_div_iff₀ hd,Real.lt_sqrt (by positivity)]
    nlinarith [edge_num.1,small_h.2]
  have h₁ : √(Real.exp (1-1/100)^2-1)/h (1/100) < 498.5 := by
    rw [div_lt_iff₀ hd,Real.sqrt_lt' (by positivity)]
    nlinarith [small_h.1,edge_num.2,Real.exp_pos (1-1/100)]
  constructor
  · apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
    rw [← Real.sinh_lt_sinh,sinh_edge,Real.sinh_eq]
    linarith [left_edge,Real.exp_pos (-(π*2.197))]
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [← Real.sinh_lt_sinh,sinh_edge,Real.sinh_eq]
  linarith [right_edge,back (by linarith [Real.pi_pos,Real.pi_gt_three] : 3 ≤ π*2.198)]

theorem line_decimal : 1.764 < line (1/100) ∧ line (1/100) < 1.765 := by
  have hb : Admissible (1/100) := by norm_num [Admissible]
  have hd : 0 < h (1/100) := hb.h_pos
  have h₀ : 127.7 < (Real.exp ((1-1/100)/2)-1)/h (1/100) := by
    rw [lt_div_iff₀ hd]
    linarith [line_num.1,small_h.2]
  have h₁ : (Real.exp ((1-1/100)/2)-1)/h (1/100) < 127.8 := by
    rw [div_lt_iff₀ hd]
    linarith [small_h.1,line_num.2]
  have hp := line_pos hb
  constructor
  · have hc : Real.cosh (π*1.764) < Real.cosh (π*line (1/100)) := by
      rw [cosh_line hb,Real.cosh_eq]
      linarith [left_line,back (by linarith [Real.pi_gt_three] : 3 ≤ π*1.764)]
    rw [Real.cosh_lt_cosh,abs_of_pos (by positivity),abs_of_pos (by positivity)] at hc
    exact lt_of_mul_lt_mul_left hc Real.pi_pos.le
  have hc : Real.cosh (π*line (1/100)) < Real.cosh (π*1.765) := by
    rw [cosh_line hb,Real.cosh_eq]
    linarith [right_line,Real.exp_pos (-(π*1.765))]
  rw [Real.cosh_lt_cosh,abs_of_pos (by positivity),abs_of_pos (by positivity)] at hc
  exact lt_of_mul_lt_mul_left hc Real.pi_pos.le

/-- At the same level as the example in §1, total length below 3.53. -/
theorem shorter_example :
    2*line (1/100) < 3.53 ∧ (Test (line (1/100)) (1/100) → MaximalAt 0.98434) := by
  have hb : Admissible (1/100) := by norm_num [Admissible]
  exact ⟨by linarith [line_decimal.2],fun h =>
    fixed_level hb le_rfl ((line_lt_edge hb).trans (edge_lt_T hb)).le h _
      (by linarith [level_example.1])⟩

theorem strip_example :
    2*edge (1/100) < 4.396 ∧ (Test (edge (1/100)) (1/100) → MaximalAt 0.98434) := by
  have hb : Admissible (1/100) := by norm_num [Admissible]
  exact ⟨by linarith [edge_decimal.2],fun h =>
    strip_level hb le_rfl (edge_lt_T hb).le h _ (by linarith [level_example.1])⟩

end
end EHWindow.Short
