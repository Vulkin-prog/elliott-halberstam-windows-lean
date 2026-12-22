module

public import Direct.Mass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Sieve Mix
variable {b : ℝ} {t s : ℕ → ℝ}

/-! Limits implicit in (2.5). These are second moments, without any
distributional assertion for individual values of the zero sums. -/

def heightRange (t s : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, |t L| ≤ (L:ℝ)^B ∧ |s L| ≤ (L:ℝ)^B

def rescaled (t s : ℕ → ℝ) (L : ℕ) := width L * (t L - s L)

def secondMoment (b : ℝ) (t s : ℕ → ℝ) (L : ℕ) : ℂ :=
  average (Q b L) (Mix.rotated b L (t L)) (Mix.rotated b L (s L)) / (width L : ℂ)

def profile (b v : ℝ) := 3*(1-b)/(16*ztwo^2*Real.sqrt (π*ν b)) *
    Real.exp ((-ν b/4)*v^2)

theorem normalized_error (hb : Admissible b) (ht : heightRange t s) :
    Tendsto (fun L => secondMoment b t s L - (profile b (rescaled t s L) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := ht
  obtain ⟨C,_,hc⟩ := Direct.covariance hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=C)).div_atTop width_tends) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [hc B,hB,eventually_gt_atTop 0] with L hh hr hL
  have he : profile b (rescaled t s L) * width L = predicted b L (t L) (s L) := by
    rw [profile,rescaled,mul_pow,width_sq,predicted,show
      -ν b/4*((L:ℝ)*(t L-s L)^2) = -ν b*L*(t L-s L)^2/4 by ring, width]
    ring
  have hn := width_pos hL
  have hn' := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [secondMoment,div_sub' hn',← Complex.ofReal_mul,mul_comm (width L),he,norm_div,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (hh _ _ hr.1 hr.2) hn.le

private theorem normalized_limit (hb : Admissible b) (ht : heightRange t s) {c : ℝ}
    (hc : Tendsto (fun L => profile b (rescaled t s L)) atTop (𝓝 c)) :
    Tendsto (secondMoment b t s) atTop (𝓝 (c:ℂ)) := by
  have he := (normalized_error hb ht).add (Complex.continuous_ofReal.continuousAt.tendsto.comp hc)
  rw [zero_add] at he
  simpa [Function.comp_def] using he

/-- At separation comparable to 1/√L, including the coinciding-height limit. -/
theorem gaussian_limit (hb : Admissible b) (ht : heightRange t s) {u : ℝ}
    (hu : Tendsto (rescaled t s) atTop (𝓝 u)) :
    Tendsto (secondMoment b t s) atTop (𝓝 (profile b u : ℂ)) :=
  normalized_limit hb ht
    ((show ContinuousAt (profile b) u by unfold profile; fun_prop).tendsto.comp hu)

/-- Decorrelation on every larger scale, of either sign. -/
theorem separated_limit (hb : Admissible b) (ht : heightRange t s)
    (hu : Tendsto (fun L => |rescaled t s L|) atTop atTop) :
    Tendsto (secondMoment b t s) atTop (𝓝 0) := by
  have he : Tendsto (fun L => (rescaled t s L)^2) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp hu
  have hx := Real.tendsto_exp_atBot.comp (he.const_mul_atTop_of_neg
    (show -ν b/4 < 0 by linarith [hb.ν_pos]))
  have hp := hx.const_mul (3*(1-b)/(16*ztwo^2*Real.sqrt (π*ν b)))
  rw [mul_zero] at hp
  simpa only [Complex.ofReal_zero] using normalized_limit hb ht hp

end
end EHWindow.Short
