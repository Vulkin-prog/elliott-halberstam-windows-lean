module

public import Windows.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Lemma 3.1, with exponential localization -/

variable {b σ : ℝ} {L : ℕ}

theorem scaled_norm (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (w : ℝ) :
    ‖scaled b L σ k w‖ = width L ^ (k+1) / amp b L σ *
      ‖iteratedDeriv k (profile b L σ) (central b L σ w)‖ := by
  rw [scaled,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (width_nn L),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp_pos ..)]

theorem profile_exp (hb : Admissible b) (hσ : Axis σ) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ v : ℝ,
      ‖iteratedDeriv k (profile b L σ) v‖ ≤ C * amp b L σ / width L ^ (k+1) *
        Real.exp (-|coordinate b L σ v|) := by
  obtain ⟨C,hC,h⟩ := scaled_exp_decay hb hσ k
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL h₀ v
  have he := hL (coordinate b L σ v)
  rw [scaled_norm,central_coordinate h₀] at he
  have hw := width_pos h₀
  have ha := amp_pos b L σ
  rw [div_mul_eq_mul_div,div_le_iff₀ ha] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

theorem exp_weight (j : ℕ) (x : ℝ) :
    Real.exp (-|x|) ≤ Real.exp 1 * j.factorial / (1+|x|)^j := by
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (pow_exp_bound j
    (show 0 ≤ 1+|x| by positivity)) (Real.exp_pos 1).le
  rw [mul_left_comm,← Real.exp_add,show 1+-(1+|x|) = -|x| by ring,mul_comm _ (Real.exp _)] at he
  exact he

theorem profiles (hb : Admissible b) (hσ : Axis σ) (j k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ v : ℝ,
      ‖iteratedDeriv k (profile b L σ) v‖ ≤
        C * amp b L σ / width L ^ (k+1) / (1+|coordinate b L σ v|)^j := by
  obtain ⟨C,hC,h⟩ := profile_exp hb hσ k
  refine ⟨C * (Real.exp 1 * j.factorial),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L hL h₀ v
  have hw := width_pos h₀
  have ha := amp_pos b L σ
  refine (hL v).trans ((mul_le_mul_of_nonneg_left (exp_weight j _) (by positivity)).trans_eq ?_)
  ring

theorem central_profile (hb : Admissible b) (hσ : Axis σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℝ,
      ‖(width L : ℂ) / amp b L σ * profile b L σ (central b L σ w) -
        bell (variance b σ) w‖ ≤ C / width L ^ gain σ := by
  simpa only [scaled,iteratedDeriv_zero,Nat.zero_add,pow_one] using central_limit hb hσ

/-- Lemma 3.1. The error is L^(-1) on the critical line and L^(-1/2)
on the other two lines. All constants are uniform in the real argument. -/
theorem lemma_3_1 (hb : Admissible b) (hσ : Axis σ) :
    (∀ j k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ v : ℝ,
      ‖iteratedDeriv k (profile b L σ) v‖ ≤
        C * amp b L σ / width L ^ (k+1) / (1+|coordinate b L σ v|)^j) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ w : ℝ,
      ‖(width L : ℂ) / amp b L σ * profile b L σ (central b L σ w) -
        bell (variance b σ) w‖ ≤ C / width L ^ gain σ) :=
  ⟨profiles hb hσ, central_profile hb hσ⟩

end
end EHWindow
