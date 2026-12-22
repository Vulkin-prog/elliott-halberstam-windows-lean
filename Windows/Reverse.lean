module

public import Windows.ScaleSharp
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


/-! # Proposition 5.1

A single integer scale covers all end points from zero to x. The freedom
to choose y(q) is kept when we restrict to the requested initial interval. -/

def chooseScale (b x : ℝ) := ⌊Real.log x / (1+d b)⌋₊

theorem chooseScale_tendsto (hb : Admissible b) :
    Tendsto (chooseScale b) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_log_atTop.atTop_div_const (by linarith [hb.d_pos] : 0 < 1+d b))

theorem chosen_log (hb : Admissible b) (hx : 1 ≤ x) :
    (1+d b)*chooseScale b x ≤ Real.log x ∧
      Real.log x ≤ (1+d b)*chooseScale b x+2 := by
  have hd : 0 < 1+d b := by linarith [hb.d_pos]
  have h := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hx) hd.le))
  have h' := (div_lt_iff₀ hd).mp
    (sub_lt_iff_lt_add.mp (Nat.sub_one_lt_floor (Real.log x/(1+d b))))
  unfold chooseScale
  constructor <;> linarith [hb.d_lt]

theorem chosen_bracket (hb : Admissible b) (hx : 1 ≤ x) :
    Y b (chooseScale b x) ≤ x ∧ x ≤ Y b (chooseScale b x) * Real.exp 2 := by
  have h := chosen_log hb hx
  have h0 := zero_lt_one.trans_le hx
  rw [← Real.log_le_log_iff (Y_pos ..) h0,← Real.log_le_log_iff h0
    (mul_pos (Y_pos ..) (Real.exp_pos _)),Real.log_mul (Y_pos ..).ne' (Real.exp_pos _).ne',
    log_Y,Real.log_exp]
  exact h

theorem chosen_moduli (hb : Admissible b) (hθ : 0 ≤ θ) (ht : θ < level b) :
    ∀ᶠ x in atTop, x^θ ≤ Q b (chooseScale b x) := by
  have hp : 0 < 1+d b := by linarith [hb.d_pos]
  obtain ⟨c,hc,hc'⟩ := exists_between ((lt_div_iff₀ hp).mp ht)
  let r := c-θ*(1+d b)
  have hr : 0 < r := sub_pos.mpr hc
  filter_upwards [eventually_ge_atTop 1,(chooseScale_tendsto hb).eventually (Xpow_le_Q hc'),
    (chooseScale_tendsto hb).eventually (eventually_real (2*θ/r))] with x hx he hl
  apply le_trans _ he
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx),exp_scale,Real.exp_le_exp]
  rw [div_le_iff₀ hr] at hl
  unfold r at hl
  linarith [mul_le_mul_of_nonneg_right (chosen_log hb hx).2 hθ]

theorem chosen_saving (hb : Admissible b) (hA : 0 < A) :
    ∀ᶠ x in atTop, Y b (chooseScale b x) * (chooseScale b x : ℝ)^(-(A+1)) ≤
      x*(Real.log x)^(-A) := by
  have ht := chooseScale_tendsto hb
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_real 1),
    ht.eventually (eventually_real (4^A))] with x hx h1 h4
  have hl : 0 < (chooseScale b x:ℝ) := by linarith
  have hp := Real.log_pos hx
  have he : Real.log x ≤ 4*(chooseScale b x:ℝ) := by
    nlinarith [(chosen_log hb hx.le).2,hb.d_lt]
  refine mul_le_mul (chosen_bracket hb hx.le).1 ?_ (by positivity) (by linarith)
  rw [Real.rpow_neg hl.le,Real.rpow_neg hp.le,
    inv_le_inv₀ (by positivity) (by positivity),Real.rpow_add_one hl.ne']
  apply (Real.rpow_le_rpow hp.le he hA.le).trans
  rw [Real.mul_rpow (by norm_num) hl.le,mul_comm]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

theorem proposition_5_1 (hb : Admissible b) (h : Weighted b (Q b)) (ht : θ < level b) :
    MaxLevel θ := by
  rcases le_or_gt 0 θ with hθ|hθ
  · intro A hA
    filter_upwards [chosen_moduli hb hθ ht,chosen_saving hb hA,eventually_ge_atTop 1,
      (chooseScale_tendsto hb).eventually (sharp_at_scale hb h (show 0 < A+1 by linarith))]
      with x hh he hx hs y hy
    let T := moduli (x^θ)
    let z := fun q => if q ∈ T then y q else 0
    obtain ⟨_,hu⟩ := chosen_bracket hb hx
    have hz : ∀ q ∈ moduli (Q b (chooseScale b x)),
        z q ∈ Set.Icc 0 (Y b (chooseScale b x) * Real.exp 2) := by
      intro q _
      unfold z
      split
      next hq => exact ⟨(hy q hq).1,(hy q hq).2.trans hu⟩
      next => exact ⟨le_rfl,by linarith⟩
    refine le_trans ?_ ((hs z hz).trans he)
    have h' : (∑ q ∈ T, sharpMax (y q) q) = ∑ q ∈ T, sharpMax (z q) q :=
      sum_congr rfl fun q hq => by simp [z,hq]
    change (∑ q ∈ T, sharpMax (y q) q) ≤ _
    rw [h']
    exact sum_le_sum_of_subset_of_nonneg (moduli_mono hh) (fun _ _ _ => sharpMax_nn ..)
  · exact max_below_half (by linarith)

end
end EHWindow
