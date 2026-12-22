module

public import Windows.Scaled
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)

/-! # Fourier inversion of the normal approximation -/

def bell (a w : ℝ) := Real.exp (-w^2/(2*a)) / Real.sqrt (2*π*a)

def normalTerm (a w z : ℝ) :=
  Complex.exp (-((a:ℂ)/2) * (z:ℂ)^2) * Complex.exp (-(z*I)*w)

variable {a b σ w : ℝ} {L : ℕ}

theorem norm_normalTerm (a w z : ℝ) : ‖normalTerm a w z‖ = Real.exp (-(a/2)*z^2) := by
  have he : -((a:ℂ)/2) * (z:ℂ)^2 = ↑(-(a/2)*z^2 : ℝ) := by push_cast; rfl
  simp only [normalTerm,he,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  simp

theorem normal_int (ha : 0 < a) (w : ℝ) : Integrable (normalTerm a w) := by
  exact (integrable_exp_neg_mul_sq (half_pos ha)).mono' (by unfold normalTerm; fun_prop)
    (Eventually.of_forall fun z => (norm_normalTerm a w z).le)

theorem integral_normal (ha : 0 < a) (w : ℝ) :
    (∫ z, normalTerm a w z) / twoπ = (bell a w : ℂ) := by
  have hb : 0 < ((a:ℂ)/2).re := by simp; positivity
  have h (z : ℝ) : normalTerm a w z =
      Complex.exp (I * (-(w:ℂ)) * z) * Complex.exp (-((a:ℂ)/2)*(z:ℂ)^2) := by
    rw [normalTerm,mul_comm]
    congr 2
    ring
  simp_rw [h]
  rw [fourierIntegral_gaussian hb]
  have hs : ((π:ℂ)/((a:ℂ)/2))^(1/2:ℂ) = ↑(Real.sqrt (2*π/a)) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  have hp : Real.sqrt (2*π/a) / (2*π) = (Real.sqrt (2*π*a))⁻¹ := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 < 2*π).le]
    have hn : 0 < Real.sqrt (2*π) := by positivity
    have hn' : 0 < Real.sqrt a := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2*π)]
  rw [hs,neg_sq,show (4:ℂ)*((a:ℂ)/2)=2*a by ring,div_eq_mul_inv,← neg_div',
    bell,div_eq_mul_inv _ (Real.sqrt _),← hp, Complex.ofReal_mul,Complex.ofReal_exp]
  unfold twoπ
  push_cast
  ring_nf

theorem gauss_scaled (hL : 0 < L) (b σ z : ℝ) :
    gauss b σ (↑(z/width L : ℝ)*I)^L =
      Complex.exp (-((variance b σ : ℂ)/2)*(z:ℂ)^2) := by
  rw [gauss_imag,← Complex.ofReal_pow,← Real.exp_natCast_mul,div_width_sq,
    show (L:ℝ) * (-variance b σ * (z^2 / (L:ℝ))/2) = -(variance b σ/2)*z^2 by
      have hh : 0 < (L:ℝ) := by positivity
      field_simp]
  rw [Complex.ofReal_exp]
  push_cast
  rfl

theorem scaledTerm_plain (b σ w z : ℝ) (L : ℕ) :
    scaledTerm b L σ 0 w 0 z =
      wave b σ (↑(z/width L : ℝ)*I)^L * Complex.exp (-(z*I)*w) := by
  simp [scaledTerm,line]

theorem scaled_plain_cts (hb : Admissible b) (hσ : Axis σ) (L : ℕ) (w : ℝ) :
    Continuous (scaledTerm b L σ 0 w 0) := by
  have he : scaledTerm b L σ 0 w 0 = fun z : ℝ =>
      wave b σ (↑(z/width L : ℝ)*I)^L * Complex.exp (-(z*I)*w) :=
    funext fun _ => scaledTerm_plain ..
  rw [he]
  have hn (z : ℝ) : den b ((σ:ℂ) + ↑(z/width L : ℝ)*I) ≠ 0 :=
    den_ne hb (by simpa using hσ.safe)
  unfold wave
  apply Continuous.mul _ (by fun_prop)
  apply Continuous.pow
  apply Continuous.div _ _ hn
  · fun_prop
  · unfold den; fun_prop

theorem scaledTerm_error (hL : 0 < L) (b σ w z : ℝ) :
    ‖scaledTerm b L σ 0 w 0 z - normalTerm (variance b σ) w z‖ ≤ (L:ℝ) *
      ‖wave b σ (↑(z/width L : ℝ)*I) - gauss b σ (↑(z/width L : ℝ)*I)‖ *
      major b σ (z/width L)^(L-1) := by
  rw [normalTerm,scaledTerm_plain, ← gauss_scaled hL,← sub_mul,norm_mul,
    show ‖Complex.exp (-((z:ℂ)*I)*w)‖=1 by simp [Complex.norm_exp],mul_one]
  have he := power_difference (le_max_left ‖wave b σ (↑(z/width L : ℝ)*I)‖
    ‖gauss b σ (↑(z/width L : ℝ)*I)‖) (le_max_right ..) (L-1)
  rwa [Nat.sub_add_cancel hL,← Nat.cast_succ,show (L-1).succ = L by omega] at he

theorem scaledTerm_compare (hb : Admissible b) (hσ : Axis σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w z : ℝ,
      ‖scaledTerm b L σ 0 w 0 z - normalTerm (variance b σ) w z‖ ≤
        (C / width L ^ gain σ) * (1+z^2)⁻¹ := by
  obtain ⟨A,hA,h⟩ := wave_gauss hb hσ
  obtain ⟨C,hC,h'⟩ := major_rescaled hb hσ (2+gain σ)
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [h',eventually_gt_atTop 0] with L hL h₀ w z
  have hp := width_pos h₀
  let V := major b σ (z/width L)
  have hn : 0 ≤ V := le_max_of_le_left (norm_nonneg _)
  have he : (L:ℝ) * (A * |z/width L|^(2+gain σ)) =
      (A/width L^gain σ)*|z|^(2+gain σ) := by
    rw [abs_div,abs_of_pos hp,div_pow,pow_add (width L),width_sq]
    have hl : 0 < (L:ℝ) := by positivity
    field_simp
  refine (scaledTerm_error h₀ b σ w z).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg L))
    (pow_nonneg hn (L-1))).trans ?_
  rw [he,mul_assoc]
  have ht := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg z) (le_add_of_nonneg_left zero_le_one) (2+gain σ))
    (pow_nonneg hn (L-1))).trans (hL z)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  ring

theorem central_limit (hb : Admissible b) (hσ : Axis σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℝ,
      ‖scaled b L σ 0 w - bell (variance b σ) w‖ ≤ C / width L ^ gain σ := by
  obtain ⟨C,hC,h⟩ := scaledTerm_compare hb hσ
  obtain ⟨D,_hD,h'⟩ := scaled_majorant hb hσ 0
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [h,h',eventually_gt_atTop 0] with L hL hL' h₀ w
  have hi : Integrable (scaledTerm b L σ 0 w 0) :=
    (integrable_inv_one_add_sq.const_mul _).mono' (scaled_plain_cts hb hσ _ _).aestronglyMeasurable
      (Eventually.of_forall (hL' w 0 (by norm_num)))
  have he := integral_cauchy (g := fun z => scaledTerm b L σ 0 w 0 z -
    normalTerm (variance b σ) w z) (hL w)
  rw [integral_sub hi (normal_int (variance_pos hb hσ) w),sub_div,integral_normal
    (variance_pos hb hσ), ← scaled_line hb h₀ hσ 0 w (by simpa using hσ.safe :
    Safe (σ+0/width L))] at he
  exact he.trans_eq (by ring)

end
end EHWindow
