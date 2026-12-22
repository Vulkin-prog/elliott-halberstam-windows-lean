module

public import Direct.LogBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open Complex (I)
open scoped ArithmeticFunction
open Sieve Mix
variable {b t a u x y U V σ A B C D : ℝ} {q n L j k : ℕ} {χ : DC q}
variable {S J : Finset ℕ} {F G : Family} {f : ℕ → ℂ}


/-! # Bounds for the coefficient norm from the two profiles -/

theorem half_cost (b t : ℝ) (L : ℕ) (hn : 0 < n) :
    n * ‖exactCoeff b L t n‖^2 =
      (Λ n * ‖profile b L (1/2) (argX L n)‖)^2 := by
  rw [half_profile _ _ hn, norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (root_pos L).le), exact_norm,
    mul_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem one_cost (b t : ℝ) (L : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 * ‖exactCoeff b L t n‖^2 =
      X L * (Λ n * ‖profile b L 1 (argX L n)‖)^2 := by
  rw [exact_norm,W_eq_profile b L hn,div_pow,root_sq]
  have hx := X_pos L
  field_simp

theorem entry_bounds (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {j n}, n ∈ piece L j →
      roof j * ‖exactCoeff b L t n‖^2 ≤ (C*L*charge b L j)^2 ∧
      roof j^2 * ‖exactCoeff b L t n‖^2 ≤ X L * (C*L*charge b L j)^2 := by
  obtain ⟨C,hC,h⟩ := piece_profile hb axis_half (by norm_num)
  obtain ⟨D,hD,hd⟩ := piece_profile hb axis_one one_ne_zero
  refine ⟨3000*(C+D),by positivity,?_⟩
  filter_upwards [h,hd,eventually_gt_atTop 0] with L hh he hL t j n hn
  have hp := piece_pos hn
  have hv := (piece_bounds hn).2.trans
    (mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _))
  have hl := cut_Λ (piece_mem hn)
  have hc := charge_nn b hL j
  have hx := X_pos L
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have H (σ : ℝ) (ha : ‖profile b L σ (argX L n)‖ ≤ (C+D)*charge b L j) :
      3 * (Λ n * ‖profile b L σ (argX L n)‖) ≤ 3000*(C+D)*L*charge b L j := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hl ha (norm_nonneg _) (by positivity))
      (show (0:ℝ) ≤ 3 by norm_num)).trans_eq ?_
    ring
  have h0 := H (1/2) ((hh hn).trans (mul_le_mul (le_add_of_nonneg_right hD.le)
    (le_add_of_nonneg_right (price_pos _ _ hL _).le) (price_pos _ _ hL _).le (by positivity)))
  have h1 := H 1 ((he hn).trans (mul_le_mul (le_add_of_nonneg_left hC.le)
    (le_add_of_nonneg_left (price_pos _ _ hL _).le) (price_pos _ _ hL _).le (by positivity)))
  constructor
  · have hm : roof j ≤ 3^2*n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    apply (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans
    rw [mul_assoc,half_cost _ _ _ hp,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h0 2
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (roof_pos _).le hv 2) (sq_nonneg _)).trans
    rw [mul_comm (n:ℝ),mul_pow,mul_assoc,one_cost _ _ _ hp,mul_left_comm,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2) hx.le

theorem piece_cost (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ j : ℕ,
      mass (piece L j) (exactCoeff b L t) ≤ (C*L*charge b L j)^2 ∧
      roof j * mass (piece L j) (exactCoeff b L t) ≤ X L * (C*L*charge b L j)^2 := by
  obtain ⟨C,hC,h⟩ := entry_bounds hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L he t j
  have hr := roof_pos j
  have hx := X_pos L
  have hsub : piece L j ⊆ moduli (roof j) :=
    fun n hn => mem_moduli.mpr ⟨piece_pos hn,(piece_bounds hn).1⟩
  constructor
  · apply le_of_mul_le_mul_left _ hr
    rw [mass,mul_sum]
    exact moduli_sum_le hr.le hsub (sq_nonneg _) (fun _ hn => (he t hn).1)
  · apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc,← sq,mass,mul_sum]
    exact moduli_sum_le hr.le hsub (by positivity) (fun _ hn => (he t hn).2)


end
end EHWindow.Direct
