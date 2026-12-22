module

public import Windows.Edges
public import Windows.SharpBridge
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
variable {b t x y u v w H A D : ℝ} {q n L : ℕ}


/-! # Maximal estimates at one logarithmic scale -/

theorem prefixes_at_scale (hb : Admissible b) (h : Weighted b (Q b)) (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℕ → ℝ,
      (∀ q ∈ moduli (Q b L), y q ∈ Set.Icc 0 (Y b L * Real.exp 2)) →
      ∑ q ∈ moduli (Q b L), prefixMax (y q) q ≤ Y b L * (L:ℝ)^(-A) := by
  filter_upwards [edge_sum hb (A+1),smooth_test hb h (A+1) (show 0 ≤ A+1+7 by linarith),
    eventually_real 2] with L he hs hl y hy
  choose a ha using fun q => maxNorm_eq (fun a : UnitClass q => (prefixSum (y q) a:ℂ))
  apply le_trans _ (rpow_two_terms (Y_pos b L).le hl (he a y hy)
    (hs a y (fun q hq => (hy q hq).2)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [prefixMax, ha q,Complex.norm_real,Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using
    norm_le_norm_sub_add (prefixSum (y q) (a q))
      (smoothed b L ((L:ℝ)^(A+1+7)) (y q) (a q))

theorem pnt_at_scale (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℝ, y ∈ Set.Icc 0 (Y b L * Real.exp 2) →
      sharpMax y 1 ≤ Y b L*(L:ℝ)^(-A) := by
  have hh : Tendsto (fun L => Y b L * Real.exp 2) atTop atTop :=
    tendsto_atTop_mono (fun L => le_mul_of_one_le_right (Y_pos b L).le
      (Real.one_le_exp_iff.mpr (by norm_num))) (tends_Y hb)
  let c := (3/4:ℝ)
  let C := 2 * Real.exp 2 ^ c
  filter_upwards [hh.eventually (uniform_sharp (by norm_num : 1/2<c)),
    hh.eventually (eventually_ge_atTop 1),X_saving (show 0 < 1-c by norm_num [c]) C 0 A]
    with L he hl hs y hy
  have hn : 1 ∈ moduli ((Y b L*Real.exp 2)^2) :=
    mem_moduli.mpr ⟨one_pos,by rw [Nat.cast_one]; exact one_le_pow₀ hl⟩
  apply (he 1 hn y hy.1 hy.2).trans
  have hp := Y_pos b L
  rw [Real.mul_rpow hp.le (Real.exp_pos _).le,mul_comm (Y b L^c),← mul_assoc]
  rw [Real.rpow_zero,mul_one] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (X_pos _).le (Y_ge_X hb L) (show 0 ≤ 1-c by norm_num [c]))
    (by positivity))
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ Y b L^c)).trans_eq
  rw [mul_right_comm,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]

theorem sharp_at_scale (hb : Admissible b) (h : Weighted b (Q b)) (hA : 0 < A) :
    ∀ᶠ L : ℕ in atTop, ∀ y : ℕ → ℝ,
      (∀ q ∈ moduli (Q b L), y q ∈ Set.Icc 0 (Y b L * Real.exp 2)) →
      ∑ q ∈ moduli (Q b L), sharpMax (y q) q ≤ Y b L * (L:ℝ)^(-A) := by
  filter_upwards [prefixes_at_scale hb h (show 0 < A+1 by linarith),pnt_at_scale hb (A+1+4),
    eventually_real 2] with L he hp hl y hy
  apply (sum_le_sum (fun q _ => sharp_prefix (y q) q)).trans
  rw [sum_add_distrib]
  apply rpow_two_terms (Y_pos b L).le hl (he y hy)
  refine weighted_sum_saving hb hl (Y_pos b L).le fun q hq => ?_
  have := moduli_nz hq
  rw [mul_div_cancel₀ _ φ_pos.ne']
  exact hp _ (hy _ hq)

end
end EHWindow
