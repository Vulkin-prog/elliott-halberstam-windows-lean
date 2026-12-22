module

public import Windows.MellinTest
public import Mathlib.Analysis.MellinInversion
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
open scoped FourierTransform
variable {b σ : ℝ} {L : ℕ} {s : ℂ}

/-! # Both transforms of the weight

On any line in the closed interval of §3 we have spare room of 1/50
in the larger pole-free strip. Moving this far in both directions
makes the logarithmic profile integrable. The Fourier inversion theorem
then applies to the restriction of F to a vertical line. -/

theorem W_mellinInv (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ)
    {x : ℝ} (hx : 0 < x) : W b L x = mellinInv σ (F b L) x := by
  rw [W,logWeight_line hb hL hσ,mellinInv,Complex.real_smul,div_eq_inv_mul]
  congr 1
  · simp [twoπ]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,mul_comm (Complex.exp _),mul_comm (↑(Real.log x):ℂ)]
  rfl

/-- A vertical restriction at Fourier frequencies in cycles per unit. -/
def sliceF (b : ℝ) (L : ℕ) (σ y : ℝ) := F b L (σ + 2*π*y*I)

theorem slice_fourier (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ) (v : ℝ) :
    𝓕 (sliceF b L σ) v = profile b L σ v := by
  have hf := Real.fourierInv_eq_fourier_neg (sliceF b L σ) (-v)
  rw [neg_neg] at hf
  rw [← hf]
  rw [profile,W_mellinInv hb hL hσ (Real.exp_pos _),
    mellinInv_eq_fourierInv _ _ (Real.exp_pos _),Real.log_exp,smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,Complex.ofReal_exp,
    ← mul_assoc,← Complex.exp_add,Complex.ofReal_mul]
  rw [show (σ:ℂ)*v + v*(-(σ:ℂ)) = 0 by ring,Complex.exp_zero,one_mul]
  rfl

def sliceNorm (b : ℝ) (L : ℕ) (σ : ℝ) := ∫ u, ‖sliceF b L σ u‖

theorem norm_profile_shift (hb : Admissible b) (hL : 0 < L)
    {a : ℝ} (ha : Safe a) (σ v : ℝ) :
    ‖profile b L σ v‖ ≤ sliceNorm b L a * Real.exp ((σ-a)*v) := by
  have h : ‖profile b L a v‖ ≤ sliceNorm b L a := by
    rw [← slice_fourier hb hL ha]
    exact Real.norm_fourier_le_integral_norm _ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [norm_profile,norm_profile,mul_right_comm,← Real.exp_add]
  ring_nf


theorem slice_as_line (b : ℝ) (L : ℕ) (σ : ℝ) :
    sliceF b L σ = fun u : ℝ => F b L (line σ (u*(2*π))) := by
  ext u
  simp [sliceF,line,mul_comm (u:ℂ)]

theorem slice_int (hb : Admissible b) (hL : 0 < L)
    (hσ : -(1/25) ≤ σ ∧ σ ≤ 1+1/100) : Integrable (𝓕 (sliceF b L σ)) := by
  have ha : Safe σ := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hm : Safe (σ-1/50) := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  have hp : Safe (σ+1/50) := ⟨by linarith [hσ.1],by linarith [hσ.2]⟩
  let C := max (sliceNorm b L (σ-1/50)) (sliceNorm b L (σ+1/50))
  have hc : Continuous (profile b L σ) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    rw [funext fun v => profile_line hb hL σ v ha]
    exact (vertical_deriv hb hL ha 0 v).continuousAt
  rw [funext (slice_fourier hb hL ha)]
  refine ((exp_abs_int (by norm_num : (0:ℝ)<1/50)).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  rcases le_total v 0 with hv|hv
  · refine (norm_profile_shift hb hL hm σ v).trans ?_
    rw [abs_of_nonpos hv,show (σ-(σ-1/50))*v = -(1/50 * -v) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · refine (norm_profile_shift hb hL hp σ v).trans ?_
    rw [abs_of_nonneg hv,show (σ-(σ+1/50))*v = -(1/50 * v) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem W_mellin (hb : Admissible b) (hL : 0 < L)
    (hs : -(1/25) ≤ s.re ∧ s.re ≤ 1+1/100) :
    mellin (W b L) s = F b L s := by
  have ha : Safe s.re := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hπ : 2*π ≠ 0 := by positivity
  have hc : Continuous (sliceF b L s.re) := by
    rw [slice_as_line]
    exact (F_continuous hb L ha).comp (continuous_id.mul continuous_const)
  have hi : Integrable (sliceF b L s.re) := by
    rw [slice_as_line]
    exact (F_int hb hL ha).comp_mul_right' hπ
  have h : (fun u : ℝ => Real.exp (-s.re*u) • W b L (Real.exp (-u))) =
      𝓕⁻ (sliceF b L s.re) := by
    funext u
    rw [Real.fourierInv_eq_fourier_neg,slice_fourier hb hL ha,profile,Complex.real_smul,
      mul_neg,neg_mul]
  rw [mellin_eq_fourier,h,hc.fourier_fourierInv_eq hi (slice_int hb hL hs),slice_as_line]
  simp only [div_mul_cancel₀ _ hπ,line_parts]

/-- The transform of the twisted weight, including both endpoints of the
enlarged strip used in equation (3.3). -/
theorem Wt_mellin (hb : Admissible b) (hL : 0 < L) (t : ℝ)
    (hs : -(1/25) ≤ s.re ∧ s.re ≤ 1+1/100) :
    MellinConvergent (Wt b L t) s ∧ mellin (Wt b L t) s = F b L (s-t*I) := by
  have hs' : -(1/25) ≤ (s-t*I).re ∧ (s-t*I).re ≤ 1+1/100 := by simpa using hs
  have eq : mellin (Wt b L t) s = F b L (s-t*I) := by
    rw [← W_mellin hb hL hs',sub_eq_add_neg,← mellin_cpow_smul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    dsimp only
    have h : 0 < x := hx
    congr 1
    rw [Wt,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
      ← Complex.ofReal_log h.le,mul_comm (↑(Real.log x):ℂ)]
    rfl
  refine ⟨?_,eq⟩
  by_contra hn
  have ha : Safe (s-t*I).re := ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
  have H : F b L (s-t*I) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (Complex.exp_ne_zero _) (den_ne hb ha))
  exact H (eq.symm.trans (integral_undef hn))


end
end EHWindow
