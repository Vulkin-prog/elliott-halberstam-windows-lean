module

public import Windows.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # Absorbing fixed powers of the logarithmic scale -/

variable {a b c B x : ℝ} {L : ℕ}

theorem eventually_real (A : ℝ) : ∀ᶠ L : ℕ in atTop, A ≤ (L:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)

theorem tends_X : Tendsto X atTop atTop :=
  Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop

theorem tends_Xpow (ha : 0 < a) : Tendsto (fun L => X L ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tends_X

theorem tends_Y (hb : Admissible b) : Tendsto (Y b) atTop atTop :=
  tends_Xpow (by linarith [hb.d_pos] : 0 < 1+d b)

theorem le_Xpow (ha : 0 < a) (C B : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^B ≤ X L ^ a := by
  have he := ((isLittleO_rpow_exp_pos_mul_atTop B ha).const_mul_left C).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he] with L hL
  rw [exp_scale]
  simp only [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hL
  exact (le_abs_self _).trans hL

theorem poly_le_X (B C : ℝ) :
    ∀ᶠ L : ℕ in atTop, (L:ℝ)^B + C ≤ X L := by
  filter_upwards [le_Xpow (show (0:ℝ)<1 by norm_num) 2 B,
    tends_X.eventually (eventually_ge_atTop (2*C))] with L hL h
  rw [Real.rpow_one] at hL
  linarith

theorem log_le_power (ha : 0 < a) (C : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * Real.log L ≤ (L:ℝ)^a := by
  have he := ((isLittleO_log_rpow_atTop ha).const_mul_left C).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he] with L hL
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) a)] at hL
  exact (le_abs_self _).trans hL

theorem gap_saving (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, Real.exp (-gap L) ≤ (L:ℝ)^(-A) := by
  filter_upwards [log_le_power (by norm_num : (0:ℝ)<1/3) A, eventually_real 1] with L hL h
  rw [Real.rpow_def_of_pos (by linarith : 0 < (L:ℝ)),Real.exp_le_exp]
  unfold gap
  linarith

theorem X_saving (ha : 0 < a) (C B A : ℝ) :
    ∀ᶠ L : ℕ in atTop, C * (L:ℝ)^B ≤ X L ^ a * (L:ℝ)^(-A) := by
  filter_upwards [le_Xpow ha C (B+A), eventually_real 1] with L hL h
  have hpos : 0 < (L:ℝ) := by linarith
  rw [Real.rpow_neg hpos.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hpos _),
    mul_assoc,← Real.rpow_add hpos]
  exact hL

theorem gap_le_linear (ha : 0 < a) :
    ∀ᶠ L : ℕ in atTop, gap L ≤ a*L := by
  have he := (tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [he.eventually (eventually_ge_atTop a⁻¹),eventually_real 1] with L hL h
  have hpos : 0 < (L:ℝ) := by linarith
  have hx : 1 ≤ a*(L:ℝ)^(2/3:ℝ) := by
    simpa [inv_le_iff_one_le_mul₀ ha,mul_comm] using (show a⁻¹ ≤ (L:ℝ)^(2/3:ℝ) from hL)
  have := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hpos.le (1/3))
  rw [one_mul,mul_assoc,← Real.rpow_add hpos,show (2/3+1/3:ℝ)=1 by norm_num,
    Real.rpow_one] at this
  exact this

theorem Q_le_R (b : ℝ) (L : ℕ) : Q b L ≤ R b L := by
  apply mul_le_of_le_one_right (R_pos _ _).le
  rw [Real.exp_le_one_iff]
  exact neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem Q_le_X (hb : Admissible b) (L : ℕ) : Q b L ≤ X L := by
  refine (Q_le_R b L).trans ?_
  rw [R,exp_scale,X,Real.exp_le_exp]
  exact mul_le_of_le_one_left (by positivity) (by linarith [hb.1])

theorem Xpow_le_Q (ha : a < 1-b) :
    ∀ᶠ L : ℕ in atTop, X L ^ a ≤ Q b L := by
  filter_upwards [gap_le_linear (sub_pos.mpr ha)] with L hL
  rw [exp_scale,Q,R,exp_scale,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem tends_Q (hb : Admissible b) : Tendsto (Q b) atTop atTop :=
  tendsto_atTop_mono' _ (Xpow_le_Q (show (1:ℝ)/2 < 1-b by linarith [hb.2]))
    (tends_Xpow (by norm_num))

theorem log_le_L {x : ℝ} (hx : 0 < x) (h : x ≤ X L) : Real.log x ≤ L :=
  (Real.log_le_log hx h).trans_eq (log_X _)

theorem R_saving (hb : Admissible b) (C B A : ℝ) :
    ∀ᶠ L : ℕ in atTop, R b L * (C * (L:ℝ)^B) ≤ X L * (L:ℝ)^(-A) := by
  filter_upwards [X_saving hb.1 C B A] with L hL
  refine (mul_le_mul_of_nonneg_left hL (R_pos b L).le).trans_eq ?_
  rw [← mul_assoc,R,← Real.rpow_add (X_pos _),sub_add_cancel,Real.rpow_one]

end
end EHWindow
