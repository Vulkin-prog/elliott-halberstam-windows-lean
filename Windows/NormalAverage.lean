module

public import Windows.NormalTail
public import Windows.NormalPNT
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

/-! # The uniform error and the integral for the short test -/

def normalCost (a : ℝ) := 3+10001*firstMoment a

theorem normalCost_pos (a : ℝ) : 0 < normalCost a := by
  unfold normalCost
  linarith [firstMoment_nn a]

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

def shortIntegral (a : ℝ) := ∫ r in (-2:ℝ)..-1, Real.exp (-(a/2)*r^2)

theorem shortIntegral_pos (a : ℝ) : 0 < shortIntegral a :=
  intervalIntegral.integral_pos (by norm_num) (by fun_prop) (fun _ _ => (Real.exp_pos _).le)
    ⟨-1,by norm_num,Real.exp_pos _⟩

theorem normalTerm_zero (a r : ℝ) :
    normalTerm a 0 r = (Real.exp (-(a/2)*r^2):ℂ) := by
  simp [normalTerm]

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


end Mix

end
end EHWindow
