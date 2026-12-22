module

public import Windows.WaveDecay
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

/-! # Rescaling the inverse Mellin integral -/

variable {b σ p w : ℝ} {k L : ℕ}

def central (b : ℝ) (L : ℕ) (σ w : ℝ) := L * drift b σ + w * width L
def coordinate (b : ℝ) (L : ℕ) (σ v : ℝ) := (v-L*drift b σ) / width L

theorem central_coordinate (hL : 0 < L) (b σ v : ℝ) :
    central b L σ (coordinate b L σ v) = v := by
  rw [central,coordinate,div_mul_cancel₀ _ (width_pos hL).ne',add_sub_cancel]

theorem coordinate_central (hL : 0 < L) (b σ w : ℝ) :
    coordinate b L σ (central b L σ w) = w := by
  rw [coordinate,central,add_sub_cancel_left,mul_div_cancel_right₀ _ (width_pos hL).ne']

def scaled (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (w : ℝ) :=
  ((width L : ℂ)^(k+1) / amp b L σ) * iteratedDeriv k (profile b L σ) (central b L σ w)

def scaledTerm (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (w p z : ℝ) :=
  (-line p z)^k * wave b σ (line (p/width L) (z/width L))^L *
    Complex.exp (-line p z * w)

theorem line_div (hL : 0 < L) (p z : ℝ) :
    (width L : ℂ) * line (p/width L) (z/width L) = line p z := by
  have hn := Complex.ofReal_ne_zero.mpr (width_pos hL).ne'
  simp only [line,Complex.ofReal_div]
  field_simp

theorem scale_eq (hb : Admissible b) (hL : 0 < L) (hσ : Axis σ) (k : ℕ) (w p z : ℝ) :
    scaledTerm b L σ k w p z = ((width L:ℂ)^k / amp b L σ) *
      integrand b L σ k (central b L σ w) (line (σ+p/width L) (z/width L)) := by
  let δ := line (p/width L) (z/width L)
  have he : line (σ+p/width L) (z/width L) = (σ:ℂ)+δ := by
    unfold δ line
    push_cast
    ring
  have hd : (width L:ℂ)*δ = line p z := line_div hL _ _
  have hx : Complex.exp ((L:ℂ)*drift b σ*δ) * Complex.exp (central b L σ w*(-δ)) =
      Complex.exp (-line p z * w) := by
    rw [← Complex.exp_add,central,← hd]
    push_cast
    congr 1
    ring
  rw [integrand,he,F_wave hb hσ,sub_add_cancel_left,scaledTerm,← hx,← hd,← mul_neg,
    mul_pow]
  change ((width L:ℂ)^k * (-δ)^k) * wave b σ δ ^ L * _ = _
  have hn := Complex.ofReal_ne_zero.mpr (amp_pos b L σ).ne'
  field_simp

theorem scaled_line (hb : Admissible b) (hL : 0 < L) (hσ : Axis σ) (k : ℕ)
    (w : ℝ) (hs : Safe (σ+p/width L)) :
    scaled b L σ k w = (∫ z, scaledTerm b L σ k w p z) / twoπ := by
  rw [scaled,profile_deriv_line hb hL hσ.safe _ _ hs,vertical]
  simp_rw [scale_eq hb hL hσ k w p]
  rw [integral_const_mul,Measure.integral_comp_div
    (fun u => integrand b L σ k (central b L σ w) (line (σ+p/width L) u)),
    abs_of_pos (width_pos hL),Complex.real_smul]
  ring

theorem norm_scaledTerm (b σ w p z : ℝ) (L k : ℕ) :
    ‖scaledTerm b L σ k w p z‖ =
    ‖line p z‖^k * ‖wave b σ (line (p/width L) (z/width L))‖^L * Real.exp (-p*w) := by
  simp [scaledTerm,Complex.norm_exp]

theorem shifted_scale (hL : 0 < L) (hp : |p| ≤ 1) : |p/width L| ≤ (width L)⁻¹ := by
  rw [abs_div,abs_of_pos (width_pos hL),div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (width_nn L)) hp

theorem scaled_majorant (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w p : ℝ, |p| ≤ 1 → ∀ z : ℝ,
      ‖scaledTerm b L σ k w p z‖ ≤ (C * Real.exp (-p*w)) * (1+z^2)⁻¹ := by
  obtain ⟨C,hC,h⟩ := wave_rescaled hb hσ k
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL h0 w p hp z
  have hl : ‖line p z‖ ≤ 1+|z| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [line_re,line_im]
    exact add_le_add_left hp _
  rw [norm_scaledTerm,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hl k) (by positivity)).trans (hL _ (shifted_scale h0 hp) z))
      (Real.exp_pos _).le

theorem integral_cauchy {g : ℝ → ℂ} {C : ℝ}
    (h : ∀ z : ℝ, ‖g z‖ ≤ C * (1+z^2)⁻¹) : ‖(∫ z, g z) / twoπ‖ ≤ C/2 := by
  have he := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C)
    (Eventually.of_forall h)
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at he
  rw [norm_div,twoπ_norm,div_le_iff₀ (by positivity)]
  linarith

theorem scaled_exp_decay (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℝ,
      ‖scaled b L σ k w‖ ≤ C * Real.exp (-|w|) := by
  obtain ⟨C,hC,h⟩ := scaled_majorant hb hσ k
  refine ⟨C/2,by positivity,?_⟩
  filter_upwards [h,shift_allowed hb hσ,eventually_gt_atTop 0] with L hL hs h0 w
  obtain ⟨p,hp,he⟩ : ∃ p : ℝ, |p| ≤ 1 ∧ p*w = |w| := by
    rcases le_total 0 w with h|h
    · exact ⟨1,by norm_num,by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by simp [abs_of_nonpos h]⟩
  rw [scaled_line hb h0 hσ k w (hs _ (shifted_scale h0 hp)).1]
  refine (integral_cauchy (hL w p hp)).trans_eq ?_
  rw [neg_mul,he]
  ring

end
end EHWindow
