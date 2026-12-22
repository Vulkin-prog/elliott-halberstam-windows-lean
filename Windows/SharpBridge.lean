module

public import Windows.Induction
public import PrimeVariance.SharpTwists
import PrimeBridge
import AffineGRH.New.Main
import PrimeVariance.Character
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


/-! # Input for the range below level one half

We need only inequalities with a fixed power margin here. We derive
them from the uniform sharp twist bound proved for the variance paper. -/

theorem sharp_twists : PrimeVariance.Mixed.UniformTwists :=
  PrimeVariance.Mixed.uniform_of_nonvanishing New.grh

theorem sharp_orthogonality [NeZero q] (a : UnitClass q) (j : ℕ) :
    ∑ χ : DC q, conj (χ a.val) *
      ∑ n ∈ Icc 1 j, PrimeVariance.Mixed.centred χ n =
      (φ q:ℂ)*(Δ j a:ℂ) := by
  have he (n : ℕ) :
      ∑ χ : DC q, conj (χ a.val) * PrimeVariance.Mixed.centred χ n =
        (φ q:ℂ) * (mark a n * Λ n:ℝ) - 1 := by
    simp only [PrimeVariance.Mixed.centred,PrimeVariance.Mixed.pole,mul_sub,sum_sub_distrib,
      mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,MulChar.one_apply a.isUnit,map_one]
    simp_rw [mul_comm (Λ n : ℂ),← mul_assoc,← sum_mul,← PrimeVariance.char_inv _ _ a.isUnit]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit,φ_complex]
    unfold mark
    split <;> simp
  simp only [mul_sum]
  rw [sum_comm]
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    mul_one,Δ,moduli,Nat.floor_natCast,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_natCast,mul_sub,mul_sum]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr φ_pos.ne')]

theorem sharp_mul [NeZero q] (hh : PrimeVariance.Mixed.SharpTwists x B)
    (hq : (q:ℝ) ≤ x^2) (hj : (n:ℝ) ≤ x) (a : UnitClass q) : |Δ n a| ≤ B := by
  have he := norm_sum_le univ (fun χ : DC q => conj (χ a.val) *
    ∑ i ∈ Icc 1 n, PrimeVariance.Mixed.centred χ i)
  rw [sharp_orthogonality,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos φ_pos,
    Complex.norm_real,Real.norm_eq_abs] at he
  apply le_of_mul_le_mul_left _ (φ_pos (q:=q))
  refine he.trans ((sum_le_sum (g:=fun _ => B) ?_).trans_eq ?_)
  · intro χ _
    rw [norm_mul,Complex.norm_conj,χ.unit_norm_eq_one,one_mul]
    exact hh.bound hq χ n hj
  · rw [sum_const,nsmul_eq_mul,card_univ,card_DC]
    rfl

theorem sharp_real [NeZero q] (hh : PrimeVariance.Mixed.SharpTwists x B)
    (hq : (q:ℝ) ≤ x^2) (hy : 0 ≤ y) (hy' : y ≤ x) :
    sharpMax y q ≤ B + 1 := by
  apply sharpMax_le.mpr
  intro a
  have he := sharp_mul hh hq ((Nat.floor_le hy).trans hy') a
  have ht := abs_sub_le (Δ y a) (Δ ⌊y⌋₊ a) 0
  rw [sub_zero,sub_zero,add_comm] at ht
  apply ht.trans
  apply add_le_add he
  rw [Δ,Δ,moduli,moduli,Nat.floor_natCast,sub_sub_sub_cancel_left,← sub_div,abs_div,
    abs_of_pos φ_pos,div_le_one φ_pos]
  exact (show |(⌊y⌋₊:ℝ) - y| ≤ 1 by
    rw [abs_le]
    constructor <;> linarith [Nat.floor_le hy,Nat.sub_one_lt_floor y]).trans φ_one_le

theorem uniform_sharp (hθ : 1/2 < θ) :
    ∀ᶠ x : ℝ in atTop, ∀ q ∈ moduli (x^2), ∀ y : ℝ, 0 ≤ y → y ≤ x →
      sharpMax y q ≤ 2*x^θ := by
  filter_upwards [sharp_twists (θ-1/2) (by linarith),eventually_ge_atTop 1]
    with x h hx q hq y hy hy'
  have := moduli_nz hq
  have hx' : 0 < x := by linarith
  apply (sharp_real h ((mem_moduli.mp hq).2.trans (by nlinarith)) hy (by linarith)).trans
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hx',add_sub_cancel]
  linarith [Real.one_le_rpow hx (by linarith : 0 ≤ θ)]


theorem power_beats_log {δ : ℝ} (hd : 0 < δ) (C A : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ A ≤ x^δ := by
  have he := ((isLittleO_log_rpow_rpow_atTop A hd).const_mul_left C).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [he,eventually_ge_atTop 0] with x hx h
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg h δ)] at hx
  exact (le_abs_self _).trans hx

theorem power_margin (hθ : θ < 1) (C A : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*x^θ ≤ x * Real.log x^(-A) := by
  filter_upwards [power_beats_log (sub_pos.mpr hθ) C A,eventually_gt_atTop 1] with x he hx
  have hp := Real.log_pos hx
  have hx' : 0 < x := by linarith
  rw [Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^θ)).trans_eq
  rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]

theorem max_below_half (hθ : θ < 1/2) : MaxLevel θ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (by linarith : 1/2 < 1-θ)
  intro A hA
  filter_upwards [uniform_sharp hr,power_margin (show θ+r<1 by linarith) 2 A,
    eventually_ge_atTop 1] with x hh he hx y hy
  have hp : 0 < x := by linarith
  have hm : x^θ ≤ x^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  apply le_trans (moduli_sum_le (by positivity) (Subset.refl (moduli (x^θ)))
    (by positivity : 0 ≤ 2*x^r) (fun q hq =>
      hh q (moduli_mono hm hq) (y q) (hy _ hq).1 (hy _ hq).2))
  rw [mul_left_comm,← Real.rpow_add hp]
  exact he

theorem point_below_half (hθ : θ < 1/2) : PointLevel θ :=
  max_implies_point (max_below_half hθ)

end
end EHWindow
