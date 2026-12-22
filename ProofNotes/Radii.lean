module

public import Windows.Tails
public import Mathlib.Analysis.SpecialFunctions.Arcosh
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

open Complex (I)
variable {b : ℝ}

/-! # Paying for the truncation in the actual kernel

The factor X^(ρ−1/2) and the numerator of F must be estimated together.
The budget after summation over moduli permits a cost X^b/√X per zero.
The edge radius suffices on the full strip. The line radius suffices on
its central line. Both are strictly smaller than T. -/

def edge (b : ℝ) :=
  Real.arsinh (√(Real.exp (1-b)^2-1) / h b) / π

def line (b : ℝ) :=
  Real.arcosh ((Real.exp ((1-b)/2)-1) / h b) / π

theorem line_arg (hb : Admissible b) : 1 < (Real.exp ((1-b)/2)-1)/h b := by
  rw [lt_div_iff₀ hb.h_pos,one_mul,h]
  linarith [Real.exp_lt_exp.mpr (show b/2 < (1-b)/2 by linarith [hb.2])]

theorem line_pos (hb : Admissible b) : 0 < line b :=
  div_pos (Real.arcosh_pos (line_arg hb)) Real.pi_pos

theorem cosh_line (hb : Admissible b) :
    Real.cosh (π*line b) = (Real.exp ((1-b)/2)-1)/h b := by
  rw [line,mul_div_cancel₀ _ Real.pi_ne_zero,Real.cosh_arcosh (line_arg hb).le]

theorem sinh_edge (b : ℝ) :
    Real.sinh (π*edge b) = √(Real.exp (1-b)^2-1)/h b := by
  rw [edge,mul_div_cancel₀ _ Real.pi_ne_zero,Real.sinh_arsinh]

theorem line_lt_edge (hb : Admissible b) : line b < edge b := by
  have he : 1 < Real.exp (1-b) := Real.one_lt_exp_iff.mpr (by linarith [hb.2])
  have hl : Real.exp ((1-b)/2) < Real.exp (1-b) :=
    Real.exp_lt_exp.mpr (by linarith [hb.2])
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [← Real.sinh_lt_sinh,sinh_edge]
  refine (Real.sinh_lt_cosh _).trans ?_
  rw [cosh_line hb,div_lt_div_iff_of_pos_right hb.h_pos]
  exact (show Real.exp ((1-b)/2)-1 < Real.exp (1-b)-1 by linarith).trans ((Real.lt_sqrt (sub_nonneg.mpr he.le)).mpr (by nlinarith))

theorem edge_lt_T (hb : Admissible b) : edge b < T b := by
  have he : Real.exp (1-b) < 3 :=
    (Real.exp_lt_exp.mpr (show 1-b<1 by linarith [hb.1])).trans Real.exp_one_lt_three
  apply lt_of_mul_lt_mul_left _ Real.pi_pos.le
  rw [← Real.sinh_lt_sinh,sinh_edge,sinh_T,div_lt_div_iff_of_pos_right hb.h_pos]
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<4)).mpr (by nlinarith [Real.exp_pos (1-b)])

theorem radii (hb : Admissible b) : 0 < line b ∧ line b < edge b ∧ edge b < T b :=
  ⟨line_pos hb,line_lt_edge hb,edge_lt_T hb⟩

end
end EHWindow.Short
