module

public import Direct.PNT
public import Windows.TupleMass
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
open Sieve Mix

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}
variable {α θ : ℝ}
theorem central_average (ha : 0 < a) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℝ, |w| ≤ (L:ℝ)^B → ∀ u v : ℝ,
      -radius L ≤ u → u ≤ v → v ≤ radius L →
      ‖gSum a b L w (atZ b L u) (atZ b L v) -
        (↑((1-b)*width L):ℂ) * (∫ r in u..v, normalTerm a w r)‖ ≤ 3+firstMoment a := by
  filter_upwards [normal_pnt ha hb B,eventually_gt_atTop 0] with L h hL w hw u v hl hu hr
  have he := h w hw _ _ (by rw [← atZ_lo]; exact atZ_mono b L hl) (atZ_mono b L hu)
    (by rw [← atZ_hi]; exact atZ_mono b L hr)
  rw [wt_change hL _ _ _ hu] at he
  refine norm_approx he ?_
  rw [add_sub_cancel_left]
  exact linear_term ha _ hu

theorem full_average (ha : 0 < a) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℝ, |w| ≤ (L:ℝ)^B →
      ‖gSum a b L w (lo b L) (hi b L) -
        (↑((1-b)*width L):ℂ) * (∫ r, normalTerm a w r)‖ ≤ normalCost a := by
  filter_upwards [central_average ha hb B] with L h w hw
  have h₀ : -radius L ≤ radius L := by unfold radius; linarith [width_nn L]
  have he := h w hw _ _ le_rfl h₀ le_rfl
  rw [atZ_lo,atZ_hi] at he
  have he' : ‖(↑((1-b)*width L):ℂ)‖ ≤ width L := by
    have hh := width_nn L
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by linarith [hb.2]) hh)]
    exact mul_le_of_le_one_left hh (by linarith [hb.1])
  refine (norm_approx he (c:=10000*firstMoment a) ?_).trans_eq (by unfold normalCost; ring)
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right he' (norm_nonneg _)).trans (tail ha w L)

theorem short_average (ha : 0 < a) (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop,
      ‖gSum a b L 0 (atZ b L (-2)) (atZ b L (-1)) -
        (↑((1-b)*width L*shortIntegral a):ℂ)‖ ≤ normalCost a := by
  filter_upwards [central_average ha hb 0,radius_tends.eventually (eventually_ge_atTop 2)]
    with L h hL
  have he := h 0 (by simp) (-2) (-1) (by linarith) (by norm_num) (by linarith)
  rw [Complex.ofReal_mul,shortIntegral,← intervalIntegral.integral_ofReal]
  simp_rw [normalTerm_zero] at he
  exact he.trans (by unfold normalCost; linarith [firstMoment_nn a])

theorem prime_covariance (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖innerPrime (core b L) (gCoeff b L t) (gCoeff b L s) -
        (curve b L t s:ℂ)‖ ≤ covCost b := by
  have ha := hb.ν_pos
  filter_upwards [full_average (by positivity : 0 < 2/ν b) hb (B+2),diff_frequency B]
    with L h hL t s ht hs
  rw [core,innerPrime_eq hb,← curve_formula hb,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (front_pos hb)]
  exact mul_le_mul_of_nonneg_left (h _ (hL _ _ ht hs)) (front_pos hb).le

theorem prime_short (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      ‖innerPrime (brief b L) (gCoeff b L t) (gCoeff b L t) -
        (↑(shortLead b*width L):ℂ)‖ ≤ covCost b := by
  have ha := hb.ν_pos
  filter_upwards [short_average (by positivity : 0 < 2/ν b) hb] with L h t
  rw [brief,innerPrime_eq hb,sub_self,mul_zero,
    show shortLead b*width L = front b*((1-b)*width L*shortIntegral (2/ν b)) by
      unfold shortLead; ring,Complex.ofReal_mul,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (front_pos hb)]
  exact mul_le_mul_of_nonneg_left h (front_pos hb).le

theorem envelope_sum (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∑ p ∈ core b L, envelope b L p ≤ coefficientCost b * width L := by
  have ha := hb.ν_pos
  filter_upwards [full_average (by positivity : 0 < 1/ν b) hb 0,eventually_gt_atTop 0]
    with L h hL
  have hh := h 0 (by simp)
  unfold coefficientCost envelope
  rw [← mul_sum,broad_sum,mul_assoc _ (_ + _),add_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (front_pos hb) (Real.exp_pos _)).le
  refine (norm_le_norm_sub_add _ _).trans (add_le_add
    (hh.trans (le_mul_of_one_le_right (normalCost_pos _).le (one_le_width hL))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by linarith [hb.2]) (width_nn L)),mul_comm _ (width L)]
  nlinarith [mul_nonneg (width_nn L) (norm_nonneg (∫ r, normalTerm (1/ν b) 0 r)),
    mul_nonneg hb.1.le (mul_nonneg (width_nn L) (norm_nonneg (∫ r, normalTerm (1/ν b) 0 r)))]

theorem als_controlled (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
        Sieve.diag (Q b L) (core b L) f g‖ ≤
        23*(stepCost b * Q b L ^ 2) := by
  filter_upwards [envelope_sum hb,local_estimate hb,eventually_gt_atTop 0]
    with L h he hL f g hf hg
  have hh := telescope_bound (F:=fun j => remainder (Q b L) (cutAt b L j) f g)
    (mul_nonneg (stepCost_pos hb).le (sq_nonneg _))
    (first_estimate hb h he hf hg) (next_estimate hb h he hf hg) L
  rw [cutAt_last hL] at hh
  exact hh

theorem diag_controlled (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖Sieve.diag (Q b L) (core b L) f g -
        (↑(density*Q b L^2):ℂ)*innerPrime (core b L) f g‖ ≤
        coefficientCost b*Q b L^2 := by
  filter_upwards [diag_precision hb,envelope_sum hb,eventually_gt_atTop 0]
    with L hh he hL f g hf hg
  have hw := width_pos hL
  apply le_of_mul_le_mul_right _ hw
  rw [Sieve.diag,innerPrime,mul_sum,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hw.le).trans ?_
  rw [sum_mul]
  have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg (Q b L))
  rw [sum_mul] at h₁
  refine le_trans (sum_le_sum ?_) (h₁.trans_eq (by ring))
  intro p hp
  rw [mul_assoc,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_conj,mul_right_comm,mul_comm (envelope b L p)]
  exact mul_le_mul (hh p hp) (product_le hf hg p)
    (by positivity) (by positivity)

theorem mixed_sieve (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
        (↑(density*Q b L^2):ℂ)*innerPrime (core b L) f g‖ ≤ sieveCost b * Q b L^2 := by
  filter_upwards [als_controlled hb,diag_controlled hb] with L h h' f g hf hg
  exact (norm_approx (h _ _ hf hg) (h' _ _ hf hg)).trans_eq (by unfold sieveCost; ring)

theorem short_fourth (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      fourth (Q b L) (shortTest b L t) ≤ 64*coefficientCost b^2 * Q b L^2 * width L^2 := by
  filter_upwards [brief_core b,envelope_sum hb,eventually_gt_atTop 0,
    (tends_Q hb).eventually (eventually_ge_atTop 1)] with L hs he hL hq t
  refine (fourth_prime hq (S:=brief b L) (fun _ hp => (mem_brief.mp hp).1)
    (fun _ hp => (mem_brief.mp hp).2.2.trans (short_le_Q hL b)) (gCoeff b L t)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nn _ _)
    ((g_controlled hb L t).mass hb he hs) 2) (by positivity)).trans_eq (by ring)

end
end EHWindow.Direct
