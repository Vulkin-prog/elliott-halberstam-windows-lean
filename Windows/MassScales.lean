module

public import Windows.BasicWeight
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

/-! # A fixed power interval around the critical centre -/

def lo (b : ℝ) (L : ℕ) := X L^(1-b-0.0001)
def hi (b : ℝ) (L : ℕ) := X L^(1-b+0.0001)
def buffer (L : ℕ) := X L^(1.3:ℝ)
def radius (L : ℕ) := 0.0001*width L

def z (b : ℝ) (L : ℕ) (x : ℝ) := (Real.log x - (1-b)*L)/width L
def atZ (b : ℝ) (L : ℕ) (u : ℝ) := Real.exp ((1-b)*L+width L*u)

theorem lo_pos (b : ℝ) (L : ℕ) : 0 < lo b L := Real.rpow_pos_of_pos (X_pos _) _
theorem hi_pos (b : ℝ) (L : ℕ) : 0 < hi b L := Real.rpow_pos_of_pos (X_pos _) _
theorem buffer_pos (L : ℕ) : 0 < buffer L := Real.rpow_pos_of_pos (X_pos _) _
theorem atZ_pos (b : ℝ) (L : ℕ) (u : ℝ) : 0 < atZ b L u := Real.exp_pos _

theorem log_lo (b : ℝ) (L : ℕ) : Real.log (lo b L) = (1-b-0.0001)*L := by
  rw [lo,exp_scale,Real.log_exp]

theorem log_hi (b : ℝ) (L : ℕ) : Real.log (hi b L) = (1-b+0.0001)*L := by
  rw [hi,exp_scale,Real.log_exp]

theorem log_atZ (b : ℝ) (L : ℕ) (u : ℝ) : Real.log (atZ b L u) = (1-b)*L+width L*u :=
  Real.log_exp _

theorem z_atZ (hL : 0 < L) (b u : ℝ) : z b L (atZ b L u) = u := by
  rw [z,log_atZ,add_sub_cancel_left,mul_div_cancel_left₀ _ (width_pos hL).ne']

theorem atZ_z (hL : 0 < L) (b : ℝ) (hx : 0 < x) : atZ b L (z b L x) = x := by
  rw [atZ,z,mul_div_cancel₀ _ (width_pos hL).ne',add_sub_cancel,Real.exp_log hx]

theorem atZ_mono (b : ℝ) (L : ℕ) : Monotone (atZ b L) :=
  fun _ _ h => Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left h (width_nn L)) _)

theorem atZ_lo (b : ℝ) (L : ℕ) : atZ b L (-radius L) = lo b L := by
  unfold atZ radius lo
  rw [exp_scale]
  congr 1
  nlinarith [width_sq L]

theorem atZ_hi (b : ℝ) (L : ℕ) : atZ b L (radius L) = hi b L := by
  unfold atZ radius hi
  rw [exp_scale]
  congr 1
  nlinarith [width_sq L]

theorem lo_one (hb : Admissible b) (L : ℕ) : 1 ≤ lo b L :=
  Real.one_le_rpow (X_one _) (by linarith [hb.2])

theorem lo_le_hi (b : ℝ) (L : ℕ) : lo b L ≤ hi b L :=
  Real.rpow_le_rpow_of_exponent_le (X_one _) (by linarith)

theorem hi_one (hb : Admissible b) (L : ℕ) : 1 ≤ hi b L :=
  (lo_one hb L).trans (lo_le_hi ..)

theorem hi_le_buffer (hb : Admissible b) (L : ℕ) : hi b L ≤ buffer L :=
  Real.rpow_le_rpow_of_exponent_le (X_one _) (by linarith [hb.1])

theorem log_hi_le (hb : Admissible b) (L : ℕ) : Real.log (hi b L) ≤ 2*L := by
  rw [log_hi]
  exact mul_le_mul_of_nonneg_right (by linarith [hb.1]) (Nat.cast_nonneg _)

theorem hi_tends (hb : Admissible b) : Tendsto (hi b) atTop atTop :=
  tends_Xpow (by linarith [hb.2] : 0 < 1-b+0.0001)

theorem radius_tends : Tendsto radius atTop atTop :=
  width_tends.const_mul_atTop (by norm_num : (0:ℝ) < 0.0001)

theorem gap_le_width (hL : 0 < L) : gap L ≤ width L := by
  unfold width gap
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (by norm_num)

theorem short_le_Q (hL : 0 < L) (b : ℝ) : atZ b L (-1) ≤ Q b L := by
  rw [← Real.log_le_log_iff (atZ_pos ..) (Q_pos ..),log_atZ,log_Q]
  linarith [gap_le_width hL]


end Mix

end
end EHWindow
