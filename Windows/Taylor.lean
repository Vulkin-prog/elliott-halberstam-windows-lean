module

public import Windows.Axis
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Local normal approximation by order of vanishing

The residual has no denominators. We compute its first three derivatives
once, including the extra cancellation on the middle line. -/

open Complex (I)
variable {b σ : ℝ}

namespace Local

def E (b σ : ℝ) (z : ℂ) :=
  (D0 b σ : ℂ) * Complex.exp (slope b σ * z - variance b σ * z^2/2)

def f (b σ : ℝ) (z : ℂ) := E b σ z - den b (σ+z)

def p (b σ : ℝ) (z : ℂ) := (slope b σ : ℂ) - variance b σ * z

def f₁ (b σ : ℝ) (z : ℂ) :=
  E b σ z * p b σ z - h b * π * Complex.cos (π*(σ+z))

def f₂ (b σ : ℝ) (z : ℂ) :=
  E b σ z * (p b σ z ^ 2 - variance b σ) + h b * (π:ℂ)^2 * Complex.sin (π*(σ+z))

def f₃ (b σ : ℝ) (z : ℂ) :=
  E b σ z * (p b σ z ^ 3 - 3*variance b σ * p b σ z) +
    h b * (π:ℂ)^3 * Complex.cos (π*(σ+z))

theorem dE (b σ : ℝ) (z : ℂ) : HasDerivAt (E b σ) (E b σ z * p b σ z) z := by
  have hd := hasDerivAt_id' z
  have hu := (hd.const_mul (slope b σ : ℂ)).sub
    (((hd.pow 2).const_mul (variance b σ : ℂ)).div_const 2)
  apply (hu.cexp.const_mul (D0 b σ : ℂ)).congr_deriv
  unfold E p
  norm_num
  ring

theorem dp (b σ : ℝ) (z : ℂ) : HasDerivAt (p b σ) (-(variance b σ : ℂ)) z := by
  apply (((hasDerivAt_id' z).const_mul (variance b σ : ℂ)).const_sub
    (slope b σ : ℂ)).congr_deriv
  ring

theorem trig (σ : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => π * (σ+w)) (π:ℂ) z := by
  apply (((hasDerivAt_id' z).const_add (σ:ℂ)).const_mul (π:ℂ)).congr_deriv
  ring

theorem d₁ (b σ : ℝ) : deriv (f b σ) = f₁ b σ := by
  ext1 z
  apply HasDerivAt.deriv
  apply ((dE b σ z).sub ((((trig σ z).csin).const_mul (h b : ℂ)).const_add 1)).congr_deriv
  unfold f₁
  ring

theorem d₂ (b σ : ℝ) : deriv (f₁ b σ) = f₂ b σ := by
  ext1 z
  apply HasDerivAt.deriv
  apply (((dE b σ z).mul (dp b σ z)).sub
    ((trig σ z).ccos.const_mul ((h b : ℂ)*π))).congr_deriv
  unfold f₂
  ring

theorem d₃ (b σ : ℝ) : deriv (f₂ b σ) = f₃ b σ := by
  ext1 z
  apply HasDerivAt.deriv
  apply (((dE b σ z).mul (((dp b σ z).pow 2).sub_const (variance b σ : ℂ))).add
    ((trig σ z).csin.const_mul ((h b : ℂ)*(π:ℂ)^2))).congr_deriv
  unfold f₃
  norm_num
  ring

theorem f_zero (b σ : ℝ) : f b σ 0 = 0 := by
  simp [f,E,den_real]

theorem f₁_zero (hb : Admissible b) (σ : ℝ) : f₁ b σ 0 = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'
  simp [f₁,E,p,slope]
  field_simp
  ring

theorem f₂_zero (hb : Admissible b) (σ : ℝ) : f₂ b σ 0 = 0 := by
  have hn := Complex.ofReal_ne_zero.mpr (D0_pos hb σ).ne'
  simp [f₂,E,p,variance]
  field_simp
  ring

theorem f₃_zero (b : ℝ) : f₃ b (1/2) 0 = 0 := by
  have h : slope b (1/2) = 0 := by
    rw [slope,show π*(1/2)=π/2 by ring,Real.cos_pi_div_two];simp
  simp only [f₃,p,h]
  simp [show (π:ℂ)*2⁻¹ = π/2 by ring]

theorem analytic_f (b σ : ℝ) : AnalyticAt ℂ (f b σ) 0 := by
  refine Differentiable.analyticAt ?_ _
  unfold f E den
  fun_prop

theorem deriv_vanish (hb : Admissible b) (σ : ℝ) :
    ∀ i < 2+gain σ, iteratedDeriv i (f b σ) 0 = 0 := by
  intro i hi
  have : i < 4 := by unfold gain at hi; split at hi <;> omega
  interval_cases i
  · rw [iteratedDeriv_zero,f_zero]
  · rw [iteratedDeriv_one,d₁,f₁_zero hb]
  · rw [iteratedDeriv_succ,iteratedDeriv_one,d₁,d₂,f₂_zero hb]
  · have hs : σ = 1/2 := by unfold gain at hi; split at hi <;> first | assumption | omega
    subst σ
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,d₁,d₂,d₃,f₃_zero]

theorem norm_factor {n : ℕ} {F : ℂ → ℂ} (ha : AnalyticAt ℂ F 0)
    (hd : ∀ i < n, iteratedDeriv i F 0 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖F z‖ ≤ C * ‖z‖^n := by
  obtain ⟨g,hg,h⟩ := (natCast_le_analyticOrderAt ha).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr hd)
  refine ⟨‖g 0‖+1,by positivity,?_⟩
  have he := hg.continuousAt.norm.tendsto.eventually
    (gt_mem_nhds (show ‖g 0‖ < ‖g 0‖+1 by linarith))
  filter_upwards [h,he] with z hz h'
  rw [hz,sub_zero,smul_eq_mul,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt h') (by positivity)

theorem compare (hb : Admissible b) {z : ℂ} (hs : Safe (((σ:ℂ)+z).re)) :
    wave b σ z - gauss b σ z = f b σ z * gauss b σ z / den b (σ+z) := by
  have hn := den_ne hb hs
  have he : E b σ z * gauss b σ z = D0 b σ * Complex.exp (slope b σ * z) := by
    rw [E,gauss,mul_assoc,← Complex.exp_add,sub_add_cancel]
  rw [wave,← he,f,sub_mul,sub_div,mul_div_cancel_left₀ _ hn]

theorem wave_bound_local (hb : Admissible b) (hσ : Axis σ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z‖ ≤ δ →
      ‖wave b σ z - gauss b σ z‖ ≤ C * ‖z‖^(2+gain σ) * ‖gauss b σ z‖ := by
  obtain ⟨C,hC,h⟩ := norm_factor (analytic_f b σ) (deriv_vanish hb σ)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨2*C,by positivity,min (ε/2) (1/16),by positivity,?_⟩
  intro z hz
  obtain ⟨hz',hz''⟩ := le_min_iff.mp hz
  have hs : Safe (((σ:ℂ)+z).re) := by
    simp only [Complex.add_re,Complex.ofReal_re,Safe]
    obtain ⟨hl,hu⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans hz'')
    constructor <;> linarith [hσ.mem.1,hσ.mem.2]
  have hD := den_ge_half hb hs
  have hf := he (y := z) (by rw [dist_zero_right]; linarith)
  rw [compare hb hs,norm_div,norm_mul,div_le_iff₀ (by linarith)]
  refine (mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
  exact le_of_eq (by ring)
end Local

theorem wave_real_bound (hb : Admissible b) (hσ : Axis σ) :
    ∃ K : ℝ, 0 < K ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, |r| ≤ δ →
      ‖wave b σ r‖ ≤ Real.exp (K*r^2) := by
  obtain ⟨C,hC,δ,hδ,h⟩ := Local.wave_bound_local hb hσ
  have ha := variance_pos hb hσ
  refine ⟨C+variance b σ/2, by positivity,min δ 1,by positivity,?_⟩
  intro r hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  have he : ‖gauss b σ r‖ = Real.exp (variance b σ/2*r^2) := by
    rw [gauss,show (variance b σ:ℂ)*(r:ℂ)^2/2= (↑(variance b σ/2*r^2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_exp,Complex.ofReal_re]
  have hu := h (r:ℂ) (by simpa using hr₁)
  rw [Complex.norm_real,Real.norm_eq_abs] at hu
  have hp : |r|^(2+gain σ) ≤ r^2 := by
    rw [← sq_abs r]
    exact pow_le_pow_of_le_one (abs_nonneg _) hr₂ (by omega)
  calc
    _ ≤ ‖wave b σ r - gauss b σ r‖ + ‖gauss b σ r‖ := norm_le_norm_sub_add _ _
    _ ≤ C*|r|^(2+gain σ)*‖gauss b σ r‖ + ‖gauss b σ r‖ := by gcongr
    _ ≤ (C*r^2+1)*‖gauss b σ r‖ := by rw [add_mul,one_mul]; gcongr
    _ ≤ Real.exp (C*r^2)*‖gauss b σ r‖ :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _)
    _ = _ := by rw [he,← Real.exp_add,add_mul]

theorem wave_imag_le (hb : Admissible b) (hσ : Axis σ) (u : ℝ) :
    ‖wave b σ (u*I)‖ ≤ 1 := by
  have he := den_core hb (s := (σ:ℂ)+u*I) (by simpa using hσ.mem.1) (by simpa using hσ.mem.2)
  rw [wave_norm hb]
  simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,mul_zero,Real.exp_zero,mul_one]
  rw [div_le_one (zero_lt_one.trans_le he)]
  refine (le_trans ?_ (Complex.re_le_norm _))
  have hr := (sin_parts ((σ:ℂ)+u*I)).1
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero] at hr
  rw [den,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hr,D0]
  have h := sin_nonneg hσ.mem.1 hσ.mem.2
  exact add_le_add_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h
    (Real.one_le_cosh _)) hb.h_pos.le) _

theorem gauss_imag_le (hb : Admissible b) (hσ : Axis σ) (u : ℝ) :
    ‖gauss b σ (u*I)‖ ≤ 1 := by
  rw [gauss_imag,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff]
  have := variance_pos hb hσ
  rw [neg_mul,neg_div]
  exact neg_nonpos.mpr (by positivity)

theorem wave_gauss (hb : Admissible b) (hσ : Axis σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖wave b σ (u*I) - gauss b σ (u*I)‖ ≤ C * |u|^(2+gain σ) := by
  obtain ⟨C,hC,δ,hδ,h⟩ := Local.wave_bound_local hb hσ
  let k := 2+gain σ
  refine ⟨max C (2/δ^k),by positivity,?_⟩
  intro u
  rcases le_total |u| δ with hu|hu
  · have he := h (u*I) (by simpa using hu)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at he
    exact he.trans ((mul_le_of_le_one_right (by positivity) (gauss_imag_le hb hσ u)).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
  · refine (norm_sub_le ..).trans ?_
    have ht : ‖wave b σ (u*I)‖ + ‖gauss b σ (u*I)‖ ≤ 2 := by
      linarith [wave_imag_le hb hσ u,gauss_imag_le hb hσ u]
    exact ht.trans (((div_le_iff₀ (pow_pos hδ k)).mp (le_max_right C (2/δ^k))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hu k) (by positivity)))

end
end EHWindow
