module

public import Windows.Width
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section


/-! # Constant terms in the small-b expansions of §§1 and 13 -/

theorem ratio_h :
    Tendsto (fun b => 4*b/h b) (𝓝[>] (0:ℝ)) (𝓝 8) := by
  have hd : HasDerivAt h (1/2) 0 := by
    unfold h
    simpa using (((hasDerivAt_id' (0:ℝ)).div_const 2).exp.sub_const 1)
  have he : Tendsto (fun b => h b/b) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) := by
    simpa only [slope_def_field,sub_zero,show h 0 = 0 by simp [h],Function.comp_def] using
      (show Tendsto (fun b => slope h 0 b) (𝓝[>] (0:ℝ)) (𝓝 (1/2)) from
        hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  have hl := (tendsto_const_nhds (x:=(4:ℝ))).div he (by norm_num)
  rw [show (4:ℝ)/(1/2) = 8 by norm_num] at hl
  exact hl.congr' (Eventually.of_forall fun b => div_div_eq_mul_div 4 (h b) b)

theorem length_limit :
    Tendsto (fun b => T b - Real.log (1/b)/π) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 16/π)) := by
  have hb : Tendsto (fun b => b) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun b => 4*b/h b + √(b^2+(4*b/h b)^2)) (𝓝[>] (0:ℝ)) (𝓝 16) := by
    have := ratio_h.add (((hb.pow 2).add (ratio_h.pow 2)).sqrt)
    rw [zero_pow (by decide : (2:ℕ)≠0),zero_add,Real.sqrt_sq (by norm_num : (0:ℝ)≤8),
      show (8:ℝ)+8 = 16 by norm_num] at this
    exact this
  refine ((hu.log (by norm_num)).div_const π).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  change 0 < b at hb
  have he : 4*b/h b + √(b^2+(4*b/h b)^2) = b * Real.exp (Real.arsinh (4/h b)) := by
    rw [Real.exp_arsinh,mul_add]
    rw [show b*√(1+(4/h b)^2) = √(b^2*(1+(4/h b)^2)) by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hb.le]]
    ring_nf
  rw [he,T,Real.log_mul hb.ne' (Real.exp_pos _).ne',Real.log_exp,one_div,Real.log_inv]
  ring

theorem minWidth_limit {a : ℝ → ℝ} {a₀ : ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 a₀))
    (h₀ : 0 ≤ a₀) :
    Tendsto (fun b => MinWidth b (a b) - Real.log (1/b)/π) (𝓝[>] 0)
      (𝓝 (Real.log (4*(1+a₀)/π)/π)) := by
  let R := fun b => π / (4*(1+a b))
  let C := π / (4*(1+a₀))
  have hc : 0 < C := by unfold C; positivity
  have hr : Tendsto R (𝓝[>] 0) (𝓝 C) := tendsto_const_nhds.div
    (tendsto_const_nhds.mul (tendsto_const_nhds.add ha)) (by positivity)
  have hb : Tendsto (fun b => b) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hi : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  have hu : Tendsto (fun b => R b*b) (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hr.mul hb,?_⟩
    filter_upwards [hi,hr.eventually_ne hc.ne'] with b hp hne using mul_ne_zero hne hp.ne'
  have hv := Real.tendsto_sin_div_nhdsNE_zero.comp hu
  have hcos := (Real.continuous_cos.tendsto 0).comp (tendsto_nhdsWithin_iff.mp hu).1
  have hq : Tendsto (fun b => Real.cos (R b*b) / (Real.sin (R b*b) / (R b*b)*R b))
      (𝓝[>] 0) (𝓝 (4*(1+a₀)/π)) := by
    have hlim := hcos.div (hv.mul hr) (by positivity)
    rw [Real.cos_zero,one_mul,one_div,show C⁻¹ = 4*(1+a₀)/π by unfold C; rw [inv_div]] at hlim
    exact hlim.congr' (Eventually.of_forall (fun _ => rfl))
  refine ((hq.log (by positivity)).div_const π).congr' ?_
  filter_upwards [hi,hr.eventually_ne hc.ne',hq.eventually_ne (by positivity : 4*(1+a₀)/π≠0)]
    with b hb' hR hh
  have he : Real.cos (R b*b) / (Real.sin (R b*b) / (R b*b)*R b) =
      b*Real.cot (R b*b) := by
    rw [Real.cot_eq_cos_div_sin,div_mul_eq_mul_div (Real.sin (R b*b)),mul_comm (R b) b,
      mul_div_mul_right _ _ hR,div_div_eq_mul_div,mul_comm b,mul_div_assoc',mul_comm b (Real.cos _)]
  rw [he] at hh
  rw [he,MinWidth,show π*b/(4*(1+a b)) = R b*b by unfold R; ring,
    Real.log_mul hb'.ne' (right_ne_zero_of_mul hh),one_div,Real.log_inv]
  ring

end
end EHWindow
