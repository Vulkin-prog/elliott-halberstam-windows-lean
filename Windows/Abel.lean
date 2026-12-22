module

public import Windows.Budget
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


/-! # Finite Abel summation and the order of the maxima -/

theorem partial_summation (c w : ℕ → ℂ) (N : ℕ) (h : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, c n * w n =
      (∑ n ∈ Icc 1 N, c n)*w N +
        ∑ n ∈ Ico 1 N, (∑ m ∈ Icc 1 n, c m) * (w n - w (n+1)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Ico_succ_top h,ih]
    ring

theorem abel_bound (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) :
    discreteMax b L t q ≤
      prefixMax ⌊ceilingX L⌋₊ q * variation b L t ⌊ceilingX L⌋₊ +
        ∑ n ∈ cut L, prefixMax n q * variation b L t n * (1/n) := by
  let N := ⌊ceilingX L⌋₊
  have hn : 1 ≤ N := Nat.floor_pos.mpr ((X_one L).trans (X_le_ceiling _))
  apply maxNorm_le.mpr
  intro a
  have he (n : ℕ) : ‖∑ m ∈ Icc 1 n, (coeff a m:ℂ)‖ ≤ prefixMax n q := by
    have hh := prefix_le n a
    simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,prefixSum,moduli,
      Nat.floor_natCast] using hh
  rw [discrete,cut,moduli,partial_summation (fun n => (coeff a n:ℂ)) (sample b L t) _ hn]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul (he _) (le_max_left ..) (norm_nonneg _) (prefixMax_nn ..)
  · apply (norm_sum_le ..).trans
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
      (fun i _ _ => mul_nonneg (mul_nonneg (prefixMax_nn ..) (variation_nn ..)) (by positivity)))
    refine sum_le_sum fun n hn => ?_
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (mem_Ico.mp hn).1)
    rw [norm_mul,mul_assoc]
    refine mul_le_mul (he _) ?_ (norm_nonneg _) (prefixMax_nn ..)
    rw [one_div,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm]
    exact le_max_right ..

theorem abel_sum (b : ℝ) (L : ℕ) (t : ℝ) (V : ℕ → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (h : ∀ n ∈ cut L,
      (∑ q ∈ moduli (V L), prefixMax n q) * variation b L t n ≤ K) :
    discreteSum b V L t ≤ K*(2+1000*L) := by
  have hp := (X_one L).trans (X_le_ceiling L)
  have he : ⌊ceilingX L⌋₊ ∈ cut L := mem_Icc.mpr ⟨Nat.floor_pos.mpr hp,le_refl _⟩
  apply (sum_le_sum fun q _ => abel_bound b L t q).trans
  rw [sum_add_distrib,← sum_mul,sum_comm]
  apply le_trans (b := K + K*(1+1000*L)) _ (le_of_eq (by ring))
  apply add_le_add (h _ he)
  have hh := harmonic_le hp
  rw [log_ceiling] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh hK)
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (h _ hn) (by positivity)

theorem forward_discrete (hb : Admissible b) {V : ℕ → ℝ} (h : ForwardRange b θ V) :
    DiscreteTest b V := by
  intro A B hB
  filter_upwards [variation_budget hb h (A+2) hB,eventually_real 1002]
    with L he hl t ht
  have hp : (0:ℝ) < L := by linarith
  have hx := X_pos L
  apply (abel_sum b L t V (by positivity) (he t ht)).trans
  exact power_absorb hx.le hp le_rfl (by positivity) (by rw [Real.rpow_two]; nlinarith)

end
end EHWindow
