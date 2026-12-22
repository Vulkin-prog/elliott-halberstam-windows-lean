module

public import Windows.PrimeError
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

/-! # Mean square of the discarded entries -/

theorem sq_divisors (hm : 1 ≤ M) :
    ∑ d ∈ Icc 1 M, τ d ^ 2 ≤ M * (1+Real.log M)^4 := by
  have hh := harmonic_τ (U:=M) (by exact_mod_cast hm) 2
  rw [moduli,Nat.floor_natCast] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2) (sq_nonneg _)

theorem sq_differences (hm : m ∈ Icc 1 M) :
    ∑ n ∈ Icc 1 M, τ (delta m n) ^ 2 ≤ 2*(M * (1+Real.log M)^4) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sq_divisors ((mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2)) zero_le_two)
  refine le_trans ?_ (sum_delta_off (mem_Icc.mp hm).2 (fun n => τ n ^ 2) (fun _ _ => sq_nonneg _))
  exact le_of_eq (sum_congr rfl fun n _ => by
    by_cases h : m=n
    · simp [h,τ]
    simp [h])

theorem price_squares (hq : 0 < Q) (M : ℕ) :
    ∑ m ∈ Icc 1 M, price Q m ^ 2 ≤
      Q^(2/3:ℝ)*Q^2 + M*(Q/Q^(2/3:ℝ))^2 := by
  let T := (Icc 1 M).filter (fun m => ¬large Q m)
  have he : T ⊆ moduli (Q^(2/3:ℝ)) := fun m hm =>
    mem_moduli.mpr ⟨(mem_Icc.mp (mem_filter.mp hm).1).1,le_of_not_gt (mem_filter.mp hm).2⟩
  refine le_trans (b:=∑ m ∈ Icc 1 M,
    ((if ¬large Q m then Q^2 else 0) + (Q/Q^(2/3:ℝ))^2)) (sum_le_sum fun m _ => ?_) ?_
  · by_cases h : large Q m
    · simp [price,h]
    simpa [price,h] using le_add_of_nonneg_right (a:=Q^2) (sq_nonneg (Q/Q^(2/3:ℝ)))
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel]
  exact add_le_add (mul_le_mul_of_nonneg_right (moduli_size (by positivity) he)
    (sq_nonneg _)) le_rfl

theorem error_squares (hq : 0 < Q) (M : ℕ) :
    ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, |errorK Q m n|^2 ≤
      8*(Q^(2/3:ℝ)*Q^2 + M*(Q/Q^(2/3:ℝ))^2)*(M * (1+Real.log M)^4) := by
  let F : Kernel := fun m n => price Q m ^ 2 * τ (delta m n) ^ 2
  have he : ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 M, F m n ≤
      (Q^(2/3:ℝ)*Q^2 + M*(Q/Q^(2/3:ℝ))^2)*(2*(M * (1+Real.log M)^4)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_squares hq M) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun m hm => by
      unfold F
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sq_differences hm) (sq_nonneg _)
  have hh (m n) : |errorK Q m n|^2 ≤ 2*F m n + 2*F n m := by
    apply (pow_le_pow_left₀ (abs_nonneg _) (error_bound hq _ _) 2).trans
    unfold F
    rw [delta_comm n m,mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (price Q m - price Q n)) (sq_nonneg (τ (delta m n)))]
  refine (sum_le_sum fun m _ => sum_le_sum fun n _ => hh m n).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_comm (f:=fun m n => F n m)]
  linarith


end Sieve

end
end EHWindow
