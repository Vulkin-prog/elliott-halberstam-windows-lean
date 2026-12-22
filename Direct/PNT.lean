module

public import Direct.Level
public import Windows.NormalPNT
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Mix
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
/-! # The classical prime number theorem on the interval used for covariance

Keep the factor t in the prime number theorem and 1/t² in the pointwise
derivative bound. Abel summation then costs at most a single logarithm
over the whole interval, without subdivision into short pieces.
-/

theorem prime_saving {A : ℝ} (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ‖partialSum logPrime x - x‖ ≤ 2*x * Real.log x ^ (-A) := by
  filter_upwards [maximal_one A hA,powers_bound,power_margin
    (by norm_num : (0.6:ℝ) < 1) 2 A,eventually_ge_atTop (1:ℝ)] with x he hp hm hx
  have hy : x ∈ Set.Icc 1 x := ⟨hx,le_rfl⟩
  have hs := (Δ_le x (1 : UnitClass 1)).trans
    (he x (show x ∈ Set.Icc 0 x from ⟨by linarith,le_rfl⟩))
  rw [← psi_one] at hs
  rw [prime_prefix,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (Chebyshev.psi x) _).trans ?_
  rw [abs_sub_comm (Chebyshev.theta _)]
  linarith [(hp x hy).trans hm]

theorem prime_scale (hb : Admissible b) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ L : ℕ in atTop, ∀ x : ℝ, lo b L ≤ x →
      ‖partialSum logPrime x - x‖ ≤ x / (L:ℝ)^A := by
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp (prime_saving (show 0 < A+1 by linarith))
  have h := tends_Xpow (by linarith [hb.2] : 0 < 1-b-0.0001)
  filter_upwards [h.eventually (eventually_ge_atTop x₀),eventually_real (4*(2:ℝ)^A),
    eventually_gt_atTop 0] with L he hl hp x hx
  have hL : 0 < (L:ℝ) := by positivity
  have hx' := (lo_pos b L).trans_le hx
  have hm : (L:ℝ) ≤ 2*Real.log x := by
    have hh := Real.log_le_log (lo_pos b L) hx
    rw [log_lo] at hh
    nlinarith [hb.2]
  have ht : 0 < Real.log x := by linarith
  refine (h₀ x (he.trans hx)).trans ?_
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),
    Real.rpow_add_one ht.ne']
  calc
    _ ≤ 2*x*(2*Real.log x)^A := by gcongr
    _ = x * (Real.log x)^A * (2*(2:ℝ)^A) := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
    _ ≤ _ := by
      rw [← mul_assoc x]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem precise_weight (ha : 0 < a) (hb : Admissible b) (hL : 0 < L)
    (hx : x ∈ Set.Icc (lo b L) (hi b L)) (hw : |w| ≤ (L:ℝ)^B) :
    ‖wt a b L w x‖ ≤ 2/x ∧
    ‖deriv (wt a b L w) x‖ ≤ (5+2*a)*(L:ℝ)^(max 1 B)/x^2 := by
  have hx' := (lo_pos b L).trans_le hx.1
  constructor
  · rw [wt,norm_div,norm_mul,Complex.norm_real x,Real.norm_eq_abs,abs_of_pos hx']
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
      (normal_le_one ha _ _)).trans (log_ratio hb hL hx)) hx'.le
  · rw [(wt_hasDeriv hx' hL a b w).deriv,norm_div,norm_mul,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos hx']
    exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _)
      (normal_le_one ha _ _)).trans (slope_bound ha hb hL hx hw)) (sq_nonneg _)


theorem normal_pnt (ha : 0 < a) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℝ, |w| ≤ (L:ℝ)^B → ∀ x y : ℝ,
      lo b L ≤ x → x ≤ y → y ≤ hi b L →
      ‖gSum a b L w x y - (∫ t in x..y, wt a b L w t)‖ ≤ 3 := by
  let k := max 1 B
  have hk : 1 ≤ k := le_max_left ..
  filter_upwards [prime_scale hb (show 0 ≤ k+2 by linarith),eventually_real (2*(5+2*a)),
    eventually_real 2,eventually_gt_atTop 0] with L he hl h₂ hL w hw x y hx hxy hy
  have h : 0 < (L:ℝ) := by positivity
  have hp := (lo_pos b L).trans_le hx
  have hp' := hp.trans_le hxy
  have hm (t : ℝ) (ht : t ∈ Set.Icc x y) : t ∈ Set.Icc (lo b L) (hi b L) :=
    ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hd (t) (ht : t ∈ Set.Icc x y) :=
    (wt_hasDeriv (hp.trans_le ht.1) hL a b w).differentiableAt
  have h₁ (t : ℝ) (ht : t ∈ Set.Icc x y) :
      ‖wt a b L w t * (partialSum logPrime t - t)‖ ≤ 1 := by
    have hu := hp.trans_le ht.1
    rw [norm_mul]
    refine (mul_le_mul (precise_weight ha hb hL (hm _ ht) hw).1
      (he t (hm _ ht).1) (norm_nonneg _) (by positivity)).trans ?_
    rw [div_mul_div_comm,mul_comm (2:ℝ) t,mul_div_mul_left _ _ hu.ne']
    apply div_le_one_of_le₀ _ (by positivity)
    exact h₂.trans ((Real.rpow_one _).ge.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
  let C := (5+2*a)/(L:ℝ)^2
  have hc : 0 < C := by unfold C; positivity
  have h₃ (t : ℝ) (ht : t ∈ Set.Ioc x y) :
      ‖deriv (wt a b L w) t * (partialSum logPrime t - t)‖ ≤ C*t⁻¹ := by
    have hu := hp.trans ht.1
    have hv := hm _ (Set.Ioc_subset_Icc_self ht)
    rw [norm_mul]
    refine (mul_le_mul (precise_weight ha hb hL hv hw).2 (he t hv.1)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_add h,Real.rpow_two]
    unfold C k
    field_simp
  have hi : IntervalIntegrable (fun t => C*t⁻¹) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hp.trans_le ht.1).ne'))
  have h₄ := intervalIntegral.norm_integral_le_of_norm_le hxy
    (ae_of_all _ h₃) hi
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hp hp',
    Real.log_div hp'.ne' hp.ne'] at h₄
  have h₅ : C * (Real.log y - Real.log x) ≤ 1 := by
    have hh := (Real.log_le_log hp' hy).trans (log_hi_le hb L)
    refine (mul_le_mul_of_nonneg_left (show Real.log y - Real.log x ≤ 2*L by
      linarith [Real.log_nonneg ((lo_one hb _).trans hx)]) hc.le).trans ?_
    rw [show C=(5+2*a)/(L:ℝ)^2 from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl h.le]
  rw [gSum_abel,abel_identity hp.le hxy hd (wt_deriv_cts hp hL a b w y).integrableOn_Icc]
  exact (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add (h₁ y ⟨hxy,le_rfl⟩) (h₁ x ⟨le_rfl,hxy⟩))) (h₄.trans h₅)).trans (by norm_num))

end
end EHWindow.Direct
