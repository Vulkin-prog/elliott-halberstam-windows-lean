module

public import Windows.MassMargins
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
open scoped ArithmeticFunction

namespace Mix

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # The oscillating weight after one logarithm is removed -/

def wt (a b : ℝ) (L : ℕ) (w x : ℝ) :=
  (↑(Real.log x / L) : ℂ) * normalTerm a w (z b L x) / x

def slopeFactor (a b : ℝ) (L : ℕ) (w x : ℝ) : ℂ :=
  1/(L:ℂ) + ↑(Real.log x / L : ℝ) *
    ((-(a:ℂ)*z b L x - I*w)/width L - 1)

theorem wt_hasDeriv (hx : 0 < x) (hL : 0 < L) (a b w : ℝ) :
    HasDerivAt (wt a b L w)
      (slopeFactor a b L w x * normalTerm a w (z b L x) / (x:ℂ)^2) x := by
  have hlog := Real.hasDerivAt_log hx.ne'
  have hz : HasDerivAt (fun x => (z b L x:ℂ)) (↑(x⁻¹/width L:ℝ)) x :=
    ((hlog.sub_const ((1-b)*L)).div_const (width L)).ofReal_comp
  have h₁ := ((hz.fun_pow 2).const_mul (-((a:ℂ)/2))).cexp
  have h₂ := (((hz.mul_const I).neg).mul_const (w:ℂ)).cexp
  have hh := (((hlog.div_const L).ofReal_comp).mul (h₁.mul h₂)).div
    (hasDerivAt_id' x).ofReal_comp (by simpa using hx.ne')
  convert hh using 1
  · rfl
  unfold slopeFactor normalTerm
  simp only [Pi.mul_apply,Pi.neg_apply]
  push_cast
  have hp := width_pos hL
  have hp' : (width L:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

theorem wt_deriv_cts (hx : 0 < x) (hL : 0 < L) (a b w y : ℝ) :
    ContinuousOn (deriv (wt a b L w)) (Set.Icc x y) := by
  let G := fun u : ℝ => slopeFactor a b L w u * normalTerm a w (z b L u) / (u:ℂ)^2
  have h (u) (hu : u ∈ Set.Icc x y) : 0 < u := hx.trans_le hu.1
  have hc : ContinuousOn G (Set.Icc x y) := by
    intro u hu
    have hu' := h _ hu
    apply ContinuousAt.continuousWithinAt
    unfold G slopeFactor normalTerm z
    have h₀ : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu'.ne'
    have h₁ := hu'.ne'
    fun_prop (disch := first | assumption | positivity)
  exact hc.congr fun u hu => (wt_hasDeriv (h _ hu) hL a b w).deriv

theorem normal_le_one (ha : 0 < a) (w x : ℝ) : ‖normalTerm a w x‖ ≤ 1 := by
  rw [norm_normalTerm,Real.exp_le_one_iff,neg_mul]
  exact neg_nonpos.mpr (by positivity)

theorem log_ratio (hb : Admissible b) (hL : 0 < L) (hx : x ∈ Set.Icc (lo b L) (hi b L)) :
    ‖(↑(Real.log x / L:ℝ):ℂ)‖ ≤ 2 := by
  have h₀ := (lo_one hb _).trans hx.1
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.log_nonneg h₀) (Nat.cast_nonneg _)),
    div_le_iff₀ (by positivity)]
  exact (Real.log_le_log ((lo_pos b L).trans_le hx.1) hx.2).trans (log_hi_le hb L)

theorem wt_bound (ha : 0 < a) (hb : Admissible b) (hL : 0 < L)
    (hx : x ∈ Set.Icc (lo b L) (hi b L)) (w : ℝ) :
    ‖wt a b L w x‖ ≤ 2/lo b L := by
  have hp := lo_pos b L
  rw [wt,norm_div,norm_mul,Complex.norm_real x,Real.norm_eq_abs,abs_of_pos (hp.trans_le hx.1)]
  exact div_le_div₀ zero_le_two ((mul_le_of_le_one_right (norm_nonneg _)
    (normal_le_one ha _ _)).trans (log_ratio hb hL hx)) hp hx.1


theorem z_bound (hL : 0 < L) (hx : x ∈ Set.Icc (lo b L) (hi b L)) :
    |z b L x| ≤ L := by
  have hp := width_pos hL
  have hx' := (lo_pos b L).trans_le hx.1
  have h₁ := Real.log_le_log (lo_pos b L) hx.1
  have h₂ := Real.log_le_log hx' hx.2
  rw [log_lo] at h₁
  rw [log_hi] at h₂
  rw [z,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  have hw := one_le_width hL
  constructor <;> nlinarith

theorem slope_bound (ha : 0 < a) (hb : Admissible b) (hL : 0 < L)
    (hx : x ∈ Set.Icc (lo b L) (hi b L)) (hw : |w| ≤ (L:ℝ)^B) :
    ‖slopeFactor a b L w x‖ ≤ (5+2*a)*(L:ℝ)^(max 1 B) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : ‖(1:ℂ)/L‖ ≤ 1 := by
    rw [norm_div,norm_one,Complex.norm_natCast]
    exact div_le_self zero_le_one hl
  have h₂ : ‖(-(a:ℂ)*z b L x - I*w)/width L - 1‖ ≤ a*L+(L:ℝ)^B+1 := by
    refine (norm_sub_le ..).trans (add_le_add ?_ norm_one.le)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (width_pos hL)]
    refine (div_le_self (norm_nonneg _) (one_le_width hL)).trans ((norm_sub_le ..).trans ?_)
    simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      Complex.norm_I,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (z_bound hL hx) ha.le) hw
  have h₃ := mul_le_mul (log_ratio hb hL hx) h₂ (norm_nonneg _) zero_le_two
  rw [← norm_mul] at h₃
  refine (norm_add_le ..).trans ((add_le_add h₁ h₃).trans ?_)
  have he := Real.rpow_le_rpow_of_exponent_le hl (le_max_left 1 B)
  rw [Real.rpow_one] at he
  nlinarith [Real.rpow_le_rpow_of_exponent_le hl (le_max_right 1 B)]

theorem wt_deriv_bound (ha : 0 < a) (hb : Admissible b) (hL : 0 < L)
    (hx : x ∈ Set.Icc (lo b L) (hi b L)) (hw : |w| ≤ (L:ℝ)^B) :
    ‖deriv (wt a b L w) x‖ ≤ (5+2*a)*(L:ℝ)^(max 1 B)/lo b L^2 := by
  have hp := lo_pos b L
  have hx' := hp.trans_le hx.1
  rw [(wt_hasDeriv hx' hL a b w).deriv,norm_div,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx']
  exact div_le_div₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg _)
    (normal_le_one ha _ _)).trans (slope_bound ha hb hL hx hw)) (by positivity)
    (pow_le_pow_left₀ hp.le hx.1 _)

end Mix

end
end EHWindow
