module

public import Windows.Centred
public import Mathlib.Analysis.Calculus.MeanValue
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


/-! # Localisation in logarithmic coordinates -/

variable {c δ : ℝ}

theorem profile_differentiable (hb : Admissible b) (hL : 0 < L) (hσ : Axis σ) :
    Differentiable ℝ (profile b L σ) := by
  intro v
  rw [funext fun x => profile_line hb hL σ x hσ.safe]
  exact (vertical_deriv hb hL hσ.safe 0 v).differentiableAt

theorem exp_save (hc : 0 < c) (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, Real.exp (-c * (L:ℝ)^δ) ≤ (L:ℝ)^(-A) := by
  filter_upwards [log_le_power hd (A/c),eventually_gt_atTop 0] with L he hL
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at he
  rw [Real.rpow_def_of_pos (by positivity) (-A),Real.exp_le_exp]
  linarith

theorem remote_profile (hb : Admissible b) (hσ : Axis σ) (j : ℕ)
    (hc : 0 < c) (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ v : ℝ, c*(L:ℝ)^δ ≤ |coordinate b L σ v| →
      ‖iteratedDeriv j (profile b L σ) v‖ ≤ (L:ℝ)^(-A)*amp b L σ := by
  obtain ⟨C,hC,h⟩ := profile_exp hb hσ j
  filter_upwards [h,exp_save hc hd (A+1),eventually_real C,eventually_gt_atTop 0]
    with L he hs hl hL v hv
  have hp := amp_pos b L σ
  have hw := width_pos hL
  have hex : Real.exp (-|coordinate b L σ v|) ≤ (L:ℝ)^(-(A+1)) :=
    (Real.exp_le_exp.mpr (by linarith)).trans hs
  have hn := (div_le_self (by positivity : 0 ≤ C*amp b L σ)
    (one_le_pow₀ (one_le_width hL) (n:=j+1))).trans (mul_le_mul_of_nonneg_right hl hp.le)
  refine (he v).trans ((mul_le_mul hn hex (Real.exp_pos _).le (by positivity)).trans_eq ?_)
  rw [mul_right_comm, mul_comm (L:ℝ),← Real.rpow_add_one (by positivity),
    show -(A+1)+1 = -A by ring]

def distant (b : ℝ) (L : ℕ) (c v : ℝ) := c*L ≤ |v-L*d b|

theorem remote_one (hb : Admissible b) (j : ℕ) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ v : ℝ, distant b L c v →
      ‖iteratedDeriv j (profile b L 1) v‖ ≤ (L:ℝ)^(-A) := by
  filter_upwards [remote_profile hb axis_one j hc (by norm_num : (0:ℝ)<1/2) A,
    eventually_gt_atTop 0] with L h hL v hv
  have hw := width_pos hL
  have he : c*(L:ℝ)^(1/2:ℝ) ≤ |coordinate b L 1 v| := by
    rw [coordinate,drift_one,abs_div,abs_of_pos hw,le_div_iff₀ hw,
      ← Real.sqrt_eq_rpow,← show width L = Real.sqrt L from rfl, mul_assoc,width_mul]
    exact hv
  simpa [amp] using h v he

theorem argX_step (L : ℕ) (hn : 0 < n) :
    argX L n ≤ argX L (n+1) ∧ argX L (n+1) - argX L n ≤ 1/n := by
  rw [argX_eq L hn,argX_eq L (by omega : 0 < n+1),Nat.cast_add_one]
  constructor
  · exact sub_le_sub (Real.log_le_log (by positivity) (by linarith)) le_rfl
  · rw [sub_sub_sub_cancel_right,← Real.log_div (by positivity) (by positivity)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

/-- Upper bound on the magnitude and one derivative on an interval. -/
def ProfileBound (b : ℝ) (L : ℕ) (σ H v : ℝ) :=
  ‖profile b L σ v‖ ≤ H ∧ ‖deriv (profile b L σ) v‖ ≤ H

theorem profile_bound (hb : Admissible b) (hσ : Axis σ) :
    ∀ᶠ L : ℕ in atTop, ∀ v, ProfileBound b L σ (L * amp b L σ) v := by
  filter_upwards [uniform_profile hb hσ 0,uniform_profile hb hσ 1] with L h hd v
  exact ⟨by simpa using h v, by simpa [iteratedDeriv_one] using hd v⟩

theorem remote_bound (hb : Admissible b) (hc : 0 < c) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ v, distant b L c v → ProfileBound b L 1 ((L:ℝ)^(-A)) v := by
  filter_upwards [remote_one hb 0 hc A,remote_one hb 1 hc A] with L h hd v hv
  exact ⟨by simpa using h v hv, by simpa [iteratedDeriv_one] using hd v hv⟩

end
end EHWindow
