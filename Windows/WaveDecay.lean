module

public import Windows.PowerDecay
public import Windows.Taylor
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

open Complex (I)

/-! # Control of the normalized factors at and near each line -/

variable {b σ r u a : ℝ} {s : ℂ} {L : ℕ}

theorem sinh_sq_lower (u : ℝ) : u^2 ≤ Real.sinh (π*u)^2 := by
  rw [← sq_abs,← sq_abs (Real.sinh _),Real.abs_sinh,abs_mul,abs_of_pos Real.pi_pos]
  exact pow_le_pow_left₀ (abs_nonneg _) ((le_mul_of_one_le_left (abs_nonneg _)
    (show 1 ≤ π by linarith [Real.pi_gt_three])).trans
    (Real.self_le_sinh_iff.mpr (by positivity))) _

theorem den_quadratic (hb : Admissible b) (hs : -(h b)/2 ≤ Real.sin (π*s.re)) :
    D0 b s.re ^ 2 * (1+(h b^2/8)*s.im^2) ≤ ‖den b s‖^2 := by
  have hh := hb.h_pos
  have hc := Real.one_le_cosh (π*s.im)
  have hlo : -(h b)^2 ≤ 2*h b*Real.sin (π*s.re) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr hc)
  have hD : D0 b s.re ^ 2 ≤ 4 := by nlinarith [D0_pos hb s.re,D0_le hb s.re]
  have hu : 2*(Real.cosh (π*s.im)-1) + s.im^2 ≤ 2*Real.sinh (π*s.im)^2 := by
    have := sinh_sq_lower s.im
    rw [Real.sinh_sq] at this ⊢
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ h b^2 / 8 * s.im^2)
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg (h b))
  rw [den_sq,mul_add,mul_one]
  conv_lhs => lhs; unfold D0
  linarith

theorem wave_vertical_sq (hb : Admissible b)
    (hs : -(h b)/2 ≤ Real.sin (π*(σ+r))) (u : ℝ) :
    ‖wave b σ (line r u)‖^2 * (1+(h b^2/8)*u^2) ≤ ‖wave b σ r‖^2 := by
  have hv := den_quadratic hb (s := (σ:ℂ)+line r u) (by simpa using hs)
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,zero_add,
    line_re,line_im] at hv
  have hD := D0_pos hb (σ+r)
  have hd : 0 < ‖den b (σ+line r u)‖^2 := lt_of_lt_of_le (by have := hb.h_pos; positivity) hv
  rw [wave_norm hb,wave_norm hb,line_re,Complex.ofReal_re,
    ← Complex.ofReal_add,den_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,div_pow,div_pow,
    div_mul_eq_mul_div,div_le_div_iff₀ hd (by positivity)]
  rw [mul_assoc,mul_comm (1+_)]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

theorem shift_allowed (hb : Admissible b) (hσ : Axis σ) :
    ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, |r| ≤ (width L)⁻¹ →
      Safe (σ+r) ∧ -(h b)/2 ≤ Real.sin (π*(σ+r)) := by
  have hs : ∀ᶠ r : ℝ in 𝓝 0, -(h b)/2 < Real.sin (π*(σ+r)) := by
    have hc : Continuous (fun r : ℝ => Real.sin (π*(σ+r))) := by fun_prop
    apply (hc.tendsto 0).eventually (lt_mem_nhds _)
    simp only [add_zero]
    linarith [sin_nonneg hσ.mem.1 hσ.mem.2,hb.h_pos]
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hs
  filter_upwards [inv_width_tends.eventually (gt_mem_nhds hε),
    inv_width_tends.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))]
    with L hL hL' r hr
  have hx := abs_lt.mp (hr.trans_lt hL')
  refine ⟨⟨by linarith [hσ.mem.1,hx.1],by linarith [hσ.mem.2,hx.2]⟩,le_of_lt (he ?_)⟩
  rw [Real.dist_eq,sub_zero]
  exact hr.trans_lt hL

theorem wave_rescaled (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ r : ℝ, |r| ≤ (width L)⁻¹ →
      ∀ z : ℝ, (1+|z|)^k * ‖wave b σ (line r (z/width L))‖^L ≤ C * (1+z^2)⁻¹ := by
  obtain ⟨K,hK,δ,hδ,hreal⟩ := wave_real_bound hb hσ
  have hh := hb.h_pos
  obtain ⟨C,hC,he⟩ := power_majorant (show 0 < h b^2/8 by positivity)
    (show 0 ≤ 2*K by positivity) k
  refine ⟨C,hC,?_⟩
  filter_upwards [he,shift_allowed hb hσ,inv_width_tends.eventually (gt_mem_nhds hδ)]
    with L hL hs hd r hr z
  apply hL (by omega) le_rfl _ _ (norm_nonneg _)
  refine (wave_vertical_sq hb (hs r hr).2 _).trans ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (hreal r (hr.trans (le_of_lt hd))) 2).trans ?_
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs,inv_pow,width_sq] at hu
  rw [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_left hu hK.le]

def major (b σ u : ℝ) := max ‖wave b σ (u*I)‖ ‖gauss b σ (u*I)‖

theorem major_sq (hb : Admissible b) (hσ : Axis σ) (u : ℝ) :
    major b σ u ^ 2 * (1 + min (h b^2/8) (variance b σ)*u^2) ≤ 1 := by
  unfold major
  rcases le_total ‖wave b σ (u*I)‖ ‖gauss b σ (u*I)‖ with h'|h'
  · rw [max_eq_right h']
    have hv := mul_le_mul_of_nonneg_right (min_le_right (h b^2/8) (variance b σ)) (sq_nonneg u)
    have he : 1 + min (h b^2/8) (variance b σ)*u^2 ≤ Real.exp (variance b σ*u^2) := by
      linarith [Real.add_one_le_exp (variance b σ*u^2)]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
    rw [gauss_imag,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,
      ← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  · rw [max_eq_left h']
    have hs : -(h b)/2 ≤ Real.sin (π*(σ+0)) := by
      rw [add_zero]
      linarith [hb.h_pos,sin_nonneg hσ.mem.1 hσ.mem.2]
    have hw := wave_vertical_sq hb hs u
    simp only [line,Complex.ofReal_zero,zero_add,wave_zero hb,norm_one,one_pow] at hw
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg u)) _) (sq_nonneg _)) hw

theorem major_rescaled (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ z : ℝ,
      (1+|z|)^k * major b σ (z/width L)^(L-1) ≤ C * (1+z^2)⁻¹ := by
  have hh := hb.h_pos
  obtain ⟨C,hC,h⟩ := power_majorant (lt_min (by positivity : 0 < h b^2 / 8)
    (variance_pos hb hσ)) (le_refl 0) k
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL z
  apply hL (by omega) (by omega) _ _ (le_max_of_le_left (norm_nonneg _))
  simpa [major] using major_sq hb hσ (z/width L)

end
end EHWindow
