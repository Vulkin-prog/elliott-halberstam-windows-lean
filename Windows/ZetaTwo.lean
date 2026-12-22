module

public import Windows.PrimitiveKernel
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open PrimeVariance (phase phase_add phase_norm phase_sub phase_neg phase_eq_one phase_sum)

namespace Sieve

variable {c d k n m H D N M : ℕ} {x y : ℚ} {B Q : ℝ}
variable {P r j ℓ : ℕ} {a U V : ℝ}
variable {q K : ℕ} {S T : Finset ℕ}
variable {A U₀ : Kernel} {f g : ℕ → ℂ} {C : ℝ}

/-! # The constant in the character count -/

def muWeight (n : ℕ) := mu n / (n:ℝ)^2

theorem muWeight_abs (n : ℕ) : |muWeight n| ≤ 1/(n:ℝ)^2 := by
  rw [muWeight,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (mu_le n) (sq_nonneg _)

theorem ztwo_ge : 1 ≤ ztwo := by
  have he : ∑ d ∈ ({1}:Finset ℕ), 1/(d:ℝ)^2 ≤ ztwo :=
    Summable.sum_le_tsum _ (fun _ _ => by positivity)
      (Real.summable_one_div_nat_pow.mpr (by decide))
  simpa using he

theorem ztwo_pos : 0 < ztwo := zero_lt_one.trans_le ztwo_ge

theorem muWeight_mul : ztwo * (∑' n, muWeight n) = 1 := by
  have he : (ztwo:ℂ) = LSeries 1 2 := by
    rw [ztwo,Complex.ofReal_tsum,LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · simp [hn,LSeries.term_def]
    simp [LSeries.term_of_ne_zero hn]
  have hm : (↑(∑' n, muWeight n):ℂ) =
      LSeries (fun n => (ArithmeticFunction.moebius n:ℂ)) 2 := by
    rw [Complex.ofReal_tsum,LSeries]
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · simp [hn,LSeries.term_def,muWeight]
    simp [LSeries.term_of_ne_zero hn,muWeight,mu]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,he,hm,Complex.ofReal_one]
  exact LSeries_one_mul_Lseries_moebius (by norm_num)

theorem muWeight_sum : HasSum muWeight (1/ztwo) := by
  have hs : Summable muWeight := Summable.of_norm_bounded
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    (fun n => by rw [Real.norm_eq_abs]; exact muWeight_abs n)
  exact hs.hasSum_iff.mpr ((eq_div_iff ztwo_pos.ne').mpr (by rw [mul_comm,muWeight_mul]))

theorem muWeight_tail (hU : 1 ≤ U) :
    |(∑ k ∈ moduli U, muWeight k) - 1/ztwo| ≤ 2/U := by
  let T := insert 0 (moduli U)
  have hk : 1 ≤ ⌊U⌋₊ := Nat.le_floor (by simpa using hU)
  have hp : (0:ℝ) < ⌊U⌋₊ := by exact_mod_cast hk
  have h₀ : 0 ∉ moduli U := by simp [mem_moduli]
  have he : (∑ k ∈ T, muWeight k) = ∑ k ∈ moduli U, muWeight k := by
    rw [sum_insert h₀]
    simp [muWeight]
  rw [← he,abs_sub_comm]
  have hl : Tendsto (fun S : Finset ℕ => ∑ n ∈ S, muWeight n) atTop (𝓝 (1/ztwo)) := muWeight_sum
  apply le_of_tendsto ((hl.sub_const (∑ k ∈ T, muWeight k)).abs)
  filter_upwards [eventually_ge_atTop T] with S hs
  rw [← sum_sdiff (show T ⊆ S from hs),add_sub_cancel_right]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun k _ => muWeight_abs k)).trans ?_)
  refine (reciprocal_square_tail hk ?_).trans ?_
  · intro k h
    have hh := (mem_sdiff.mp h).2
    simp only [T,mem_insert,moduli,mem_Icc] at hh
    omega
  · rw [div_le_div_iff₀ hp (by linarith)]
    linarith [Nat.lt_floor_add_one U,show (1:ℝ) ≤ ⌊U⌋₊ by exact_mod_cast hk]


end Sieve

end
end EHWindow
