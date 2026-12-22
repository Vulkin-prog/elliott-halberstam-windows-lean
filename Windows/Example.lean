module

public import Windows.Printed
public import Windows.Lengths
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section


/-! # The common interval at b = 1/100 -/

theorem half_example : T (1/100) < 2.35 := by
  have hn := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.38) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at hn
  have h₁ : 2.71828 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h₂ : 1601 < Real.exp (π*2.35) := by
    refine lt_trans ?_ (Real.exp_lt_exp.mpr
      (show (7:ℝ)+0.38<π*2.35 by linarith [Real.pi_gt_d6]))
    rw [Real.exp_add,show (7:ℝ) = (↑(7:ℕ):ℝ)*1 by norm_num,Real.exp_natCast_mul,show (0.38:ℝ)=19/50 by norm_num]
    refine lt_of_lt_of_le ?_ (mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁.le _) hn
      (by norm_num) (by positivity))
    norm_num
  have h₃ := Real.exp_le_one_iff.mpr (show -(π*2.35) ≤ 0 by linarith [Real.pi_pos])
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [← Real.sinh_lt_sinh,sinh_T,Real.sinh_eq]
  have hh : 0.005 ≤ h (1/100) := by linarith [h_lower (1/100)]
  have he : 4/h (1/100) ≤ 800 := by
    rw [div_le_iff₀ (by linarith : 0 < h (1/100))]
    linarith
  linarith

theorem shift_example : 0.005747 < d (1/100) ∧ d (1/100) < 0.005748 := by
  have hh := Real.exp_bound (by norm_num : |(1/100:ℝ)/2| ≤ 1) (by decide : 0 < 4)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  have hl : 0.00501252 ≤ h (1/100) := by
    unfold h; norm_num; linarith [(abs_le.mp hh).1]
  have hr : h (1/100) ≤ 0.00501253 := by
    unfold h; norm_num; linarith [(abs_le.mp hh).2]
  unfold d
  constructor
  · linarith [mul_le_mul Real.pi_gt_d6.le hl (by norm_num) Real.pi_pos.le]
  · linarith [mul_le_mul Real.pi_lt_d6.le hr (by linarith) (by norm_num)]

theorem level_example : 0.984342 < level (1/100) ∧ level (1/100) < 0.984343 := by
  obtain ⟨hl,hr⟩ := shift_example
  have hh : 0 < 1+d (1/100) := by linarith
  rw [level,lt_div_iff₀ hh,div_lt_iff₀ hh]
  constructor <;> linarith

theorem example_fixed :
    T (1/100) < 2.35 ∧ (PairEstimate (1/100) → MaximalAt 0.98434) :=
  ⟨half_example,fun h => maximalAt_iff.mpr (pair_sufficient
    (by norm_num [Admissible]) (pairEstimate_iff.mp h) _ (by linarith [level_example.1]))⟩

end
end EHWindow
