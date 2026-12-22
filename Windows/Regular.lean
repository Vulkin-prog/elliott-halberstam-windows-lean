module

public import Windows.TrigTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}


/-! # Division by the profile on a growing interval -/

def massProfile (b : ℝ) (L : ℕ) (w : ℝ) := profile b L 1 (L*d b + w)

theorem bell_lower {a : ℝ} (ha : 0 < a) (hx : |x| ≤ 1) :
    0 < bell a 1 ∧ bell a 1 ≤ bell a x := by
  unfold bell
  have hh : x^2 ≤ 1 := by nlinarith [abs_le.mp hx]
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (by positivity)⟩

theorem mass_lower (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℝ, |w| ≤ width L → 1 ≤ L * ‖massProfile b L w‖ := by
  let c := bell (variance b 1) 1
  have hc : 0 < c := (bell_lower (variance_pos hb axis_one) (show |1| ≤ (1:ℝ) by simp)).1
  obtain ⟨C,hC,h⟩ := central_profile hb axis_one
  filter_upwards [h,width_tends.eventually (eventually_ge_atTop ((C+1)/c)),
    eventually_gt_atTop 0] with L he hl hL w hw
  have hp := width_pos hL
  let z := w/width L
  have hz : |z| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hw
  have hh := he z
  have h₀ : central b L 1 z = L*d b + w := by
    rw [central,drift_one]
    unfold z
    rw [div_mul_cancel₀ _ hp.ne']
  have hg : gain 1 = 1 := by unfold gain; norm_num
  have ha : amp b L 1 = 1 := by simp [amp]
  rw [h₀,hg,pow_one,ha,Complex.ofReal_one,div_one] at hh
  have h1 := (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl hh)
  have hc' : c ≤ bell (variance b 1) z := (bell_lower (variance_pos hb axis_one) hz).2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hc.trans_le hc'),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h1
  rw [div_le_iff₀ hc] at hl
  have he' := mul_le_mul_of_nonneg_left (hc'.trans h1) hp.le
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← mul_assoc,width_mul] at he'
  unfold massProfile
  linarith

theorem mass_lipschitz (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ x y, ‖massProfile b L x - massProfile b L y‖ ≤ L*|x-y| := by
  filter_upwards [profile_bound hb axis_one,eventually_gt_atTop 0] with L hd hp x y
  have hh := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => profile_differentiable hb hp axis_one u) (fun u _ => (hd u).2)
    (Set.mem_univ (L*d b + y)) (Set.mem_univ (L*d b + x))
  simpa only [amp,ite_eq_right one_ne_zero,mul_one,Real.norm_eq_abs,add_sub_add_left_eq_sub,
    massProfile] using hh

theorem exp_lipschitz (hx : x ≤ 2) (hy : y ≤ 2) :
    |Real.exp x - Real.exp y| ≤ 9 * |x-y| := by
  have h : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have he := (convex_Iic (𝕜:=ℝ) (2:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => Real.differentiable_exp v)
    (fun v hv => show ‖deriv Real.exp v‖ ≤ 9 by
      rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr hv).trans h)
    hy hx
  simpa only [Real.norm_eq_abs] using he

theorem mul_distance (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring,← norm_mul,← norm_mul]
  exact norm_add_le ..

def inverseWeight (b : ℝ) (L : ℕ) (x : ℝ) :=
  (Real.exp x:ℂ) * (massProfile b L x)⁻¹

def inside (L : ℕ) (x : ℝ) := |x| ≤ width L ∧ x ≤ 2

theorem regular_inverse (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop,
      (∀ x, inside L x → ‖inverseWeight b L x‖ ≤ (L:ℝ)^2) ∧
      (∀ x y, inside L x → inside L y →
        ‖inverseWeight b L x - inverseWeight b L y‖ ≤ (L:ℝ)^4*|x-y|) := by
  filter_upwards [mass_lower hb,mass_lipschitz hb,eventually_real 20]
    with L he ht hl
  have hn (x : ℝ) (hx : inside L x) : massProfile b L x ≠ 0 := by
    intro hz
    have := he x hx.1
    norm_num [hz] at this
  have hi (x : ℝ) (hx : inside L x) : ‖(massProfile b L x)⁻¹‖ ≤ (L:ℝ) := by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hn x hx))]
    exact he x hx.1
  have hx (x : ℝ) (h : inside L x) : ‖(Real.exp x:ℂ)‖ ≤ 9 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (Real.exp_le_exp.mpr h.2).trans
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  constructor
  · intro x h
    rw [inverseWeight,norm_mul]
    exact (mul_le_mul (hx x h) (hi x h) (norm_nonneg _) (by norm_num)).trans (by nlinarith)
  · intro x y hu hv
    have hj : ‖(massProfile b L x)⁻¹ - (massProfile b L y)⁻¹‖ ≤ (L:ℝ)^3 * |x-y| := by
      rw [inv_sub_inv' (hn x hu) (hn y hv),norm_mul,norm_mul,norm_sub_rev (massProfile b L y)]
      exact (mul_le_mul (mul_le_mul (hi x hu) (ht x y) (norm_nonneg _) (by positivity))
        (hi y hv) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h₀ : ‖(Real.exp x:ℂ) - Real.exp y‖ ≤ 9*|x-y| := by
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact exp_lipschitz hu.2 hv.2
    apply (mul_distance ..).trans
    apply (add_le_add (mul_le_mul h₀ (hi x hu) (norm_nonneg _) (by positivity))
      (mul_le_mul (hx y hv) hj (norm_nonneg _) (by norm_num))).trans
    have ha : 9*(L:ℝ)+9*(L:ℝ)^3 ≤ (L:ℝ)^4 := by
      have h₁ := le_self_pow₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 3 ≠ 0)
      nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (L:ℝ)^3)]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right ha (abs_nonneg _))

end
end EHWindow
