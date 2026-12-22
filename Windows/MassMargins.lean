module

public import Windows.MassScales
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

/-! # Power margins, uniform in the indicated intervals -/

theorem log_Q_lower (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, 0.74*L ≤ Real.log (Q b L) := by
  filter_upwards [gap_le_linear (by norm_num : (0:ℝ) < 0.01)] with L hL
  rw [log_Q]
  nlinarith [hb.2]

theorem buffer_le (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, buffer L ≤ Q b L ^ 2 := by
  filter_upwards [log_Q_lower hb] with L hl
  have hp := Q_pos b L
  rw [← Real.log_le_log_iff (buffer_pos _) (by positivity),buffer,exp_scale,
    Real.log_exp,Real.log_pow]
  push_cast
  linarith

theorem buffer_cut (L : ℕ) : buffer L ≤ ceilingX L :=
  Real.rpow_le_rpow_of_exponent_le (X_one _) (by norm_num)

theorem fits (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, hi b L ≤ Q b L ^ (1.001:ℝ) := by
  filter_upwards [gap_le_linear (by norm_num : (0:ℝ)<0.0001)] with L hl
  have hp := Q_pos b L
  rw [← Real.log_le_log_iff (hi_pos ..) (by positivity),log_hi,Real.log_rpow hp,log_Q]
  nlinarith [hb.2]

theorem margin_two (hb : Admissible b) (C B : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^B * hi b L^(1.6:ℝ) ≤ lo b L^2 := by
  filter_upwards [le_Xpow (by norm_num : (0:ℝ) < 0.2) C B] with L hL
  have hp := X_pos L
  refine (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (hi_pos b L).le _)).trans ?_
  unfold hi lo
  rw [← Real.rpow_mul hp.le,← Real.rpow_add hp,← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_le (X_one _) (by push_cast; linarith [hb.2])

theorem margin_one (hb : Admissible b) (C B : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^B * hi b L^(0.6:ℝ) ≤ lo b L := by
  filter_upwards [le_Xpow (by norm_num : (0:ℝ) < 0.2) C B] with L hL
  have hp := X_pos L
  refine (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (hi_pos b L).le _)).trans ?_
  unfold hi lo
  rw [← Real.rpow_mul hp.le,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (X_one _) (by linarith [hb.2])

theorem margin_lo (hb : Admissible b) (C B : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^B ≤ lo b L :=
  le_Xpow (by linarith [hb.2] : 0 < 1-b-0.0001) C B

theorem in_window (hL : 0 < L) (hx : 0 < x) :
    x ∈ Set.Ioc (lo b L) (hi b L) ↔ z b L x ∈ Set.Ioc (-radius L) (radius L) := by
  have hp := width_pos hL
  rw [Set.mem_Ioc,Set.mem_Ioc,← Real.log_lt_log_iff (lo_pos ..) hx,
    ← Real.log_le_log_iff hx (hi_pos ..),log_lo,log_hi,z,lt_div_iff₀ hp,div_le_iff₀ hp,radius]
  constructor <;> intro h <;> constructor <;> nlinarith [width_sq L,h.1,h.2]


end Mix

end
end EHWindow
