module

public import ProofNotes.Radii
public import Windows.Lengths
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section



/-! # Constant terms saved as b tends to zero -/

private theorem radius_limit {w f : ℝ → ℝ} {a s : ℝ}
    (ha : 0 < a) (hf : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hw : ∀ b, Admissible b → Real.exp (π*w b) =
      f b / h b + √((f b / h b)^2 + s)) :
    Tendsto (fun b => w b - Real.log (1/b)/π) (𝓝[>] 0) (𝓝 (Real.log (4*a)/π)) := by
  let g := fun b => f b / h b * b
  have hh : Tendsto g (𝓝[>] 0) (𝓝 (2*a)) := by
    have hu := (hf.mul ratio_h).div_const 4
    rw [show a*8/4=2*a by ring] at hu
    exact hu.congr' (Eventually.of_forall fun b => by unfold g; ring)
  have hb : Tendsto (fun b => b) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have he : Tendsto (fun b => g b + √((g b)^2 + b^2*s)) (𝓝[>] 0) (𝓝 (4*a)) := by
    have hh' := hh.add (((hh.pow 2).add ((hb.pow 2).mul_const s)).sqrt)
    rw [zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,Real.sqrt_sq (by positivity),
      show 2*a+2*a=4*a by ring] at hh'
    exact hh'
  refine ((he.log (by positivity)).div_const π).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds] with b hp hu
  have hpos : 0 < b := hp
  have heq : g b + √((g b)^2 + b^2*s) = b * Real.exp (π*w b) := by
    rw [hw b ⟨hp,hu⟩,mul_add]
    rw [show b*√((f b/h b)^2+s) = √(b^2*((f b/h b)^2+s)) by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hpos.le]]
    unfold g
    ring_nf
  rw [heq,Real.log_mul hpos.ne' (Real.exp_pos _).ne',Real.log_exp,one_div,Real.log_inv]
  field_simp [Real.pi_ne_zero]
  ring

theorem edge_limit :
    Tendsto (fun b => edge b - Real.log (1/b)/π) (𝓝[>] 0)
      (𝓝 (Real.log (4*√(Real.exp 1^2-1))/π)) := by
  refine radius_limit (f:=fun b => √(Real.exp (1-b)^2-1)) (s:=1) ?_ ?_ ?_
  · have := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)
    exact Real.sqrt_pos.mpr (by nlinarith)
  · simpa using (show ContinuousWithinAt (fun b : ℝ => √(Real.exp (1-b)^2-1))
      (Set.Ioi 0) 0 from (by fun_prop)).tendsto
  intro b _
  rw [edge,mul_div_cancel₀ _ Real.pi_ne_zero,Real.exp_arsinh,add_comm (1:ℝ)]

theorem line_limit :
    Tendsto (fun b => line b - Real.log (1/b)/π) (𝓝[>] 0)
      (𝓝 (Real.log (4*(Real.exp (1/2)-1))/π)) := by
  refine radius_limit (f:=fun b => Real.exp ((1-b)/2)-1) (s:=-1) ?_ ?_ ?_
  · exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  · simpa using (show ContinuousWithinAt (fun b : ℝ => Real.exp ((1-b)/2)-1)
      (Set.Ioi 0) 0 from (by fun_prop)).tendsto
  intro b hb
  rw [line,mul_div_cancel₀ _ Real.pi_ne_zero,Real.exp_arcosh (line_arg hb).le,sub_eq_add_neg
    (((Real.exp ((1-b)/2)-1)/h b)^2)]

end
end EHWindow.Short
