module

public import Windows.Slope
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
variable {u v : ℕ}

/-! # The norm of the error made by freezing distances -/

@[simp] theorem first_card (K : ℕ) : (firstK K).card = K := by simp [firstK,Nat.card_Icc]

namespace Level
variable (h : Level Q M P H)
include h

theorem k_harmonic :
    ∑ k ∈ firstK (P^3), 1/(k:ℝ) ≤ 3*(P:ℝ) :=
  (first_harmonic (Nat.pow_pos h.p)).trans (by linarith [h.log_cube])

theorem j_harmonic (hk : k ∈ firstK (P^3)) :
    ∑ j ∈ firstK (2*k*P), 1/(j:ℝ) ≤ 5*(P:ℝ) := by
  have hp := h.p
  have hk' : 0 < k := (mem_Icc.mp hk).1
  apply (first_harmonic (by positivity)).trans
  have h₁ := Real.log_le_log (show (0:ℝ) < k by positivity)
    (Nat.cast_le.mpr (mem_Icc.mp hk).2)
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos h.pp,h.log_cube,h.preal]

theorem j_row (hm : m ≤ M) (hk : k ∈ firstK (P^3)) :
    ∑ n ∈ Icc 1 M, ∑ j ∈ firstK (2*k*P), slopeCost Q H k j (delta m n) ≤
      50*Q*H*(P:ℝ)^2 := by
  have hp := h.pp
  have hq := h.qp
  have hk' : 0 < k := (mem_Icc.mp hk).1
  rw [sum_comm]
  apply (sum_le_sum fun j _ => slopeCost_row hq h.hp hm k j).trans
  have he : ∑ j ∈ firstK (2*k*P), (M:ℝ)*(2*H/(j:ℝ)) ≤
      (Q*P)*(2*H)*(5*P) := by
    refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_right h.short
      (by positivity : 0 ≤ 2*(H:ℝ))) (h.j_harmonic hk)
        (sum_nonneg fun _ _ => by positivity) (by positivity))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,first_card]
  push_cast
  have ht : 2*(k:ℝ)*P*(20*H*(Q/k)) = 40*Q*H*P := by field_simp; ring
  rw [ht]
  linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ h.one.le (by decide : 2 ≠ 0))
    (show 0 ≤ 40*Q*H by positivity)]

theorem k_row (hm : m ∈ Icc 1 M) (hk : k ∈ firstK (P^3)) :
    ∑ n ∈ Icc 1 M, ∑ j ∈ firstK (2*k*P), ∑ l ∈ firstK (P^3),
      |piece Q k j l (delta m n) (delta m n) -
        piece Q k j l (delta m n) (delta (anchor H m) (anchor H n))| ≤
      150*Q*H*(P:ℝ)^3 := by
  have hq := h.qp
  refine le_trans (b:=∑ n ∈ Icc 1 M, ∑ j ∈ firstK (2*k*P), ∑ l ∈ firstK (P^3),
    1/(l:ℝ) * slopeCost Q H k j (delta m n)) ?_ ?_
  · exact sum_le_sum fun n hn => sum_le_sum fun j hj => sum_le_sum fun l _ =>
      piece_change hq (mem_Icc.mp hj).1
        (anchor_change h.hp (mem_Icc.mp hm).1 (mem_Icc.mp hn).1) k l
  simp_rw [← sum_mul,← mul_sum]
  exact (mul_le_mul h.k_harmonic (h.j_row (mem_Icc.mp hm).2 hk) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => slopeCost_nn hq.le ..) (by positivity)).trans_eq (by ring)

theorem approx_row (hm : m ∈ Icc 1 M) :
    ∑ n ∈ Icc 1 M, |shortK Q (P^3) m n - approxK Q P H m n| ≤ 150*Q^2/P := by
  refine le_trans (b:=∑ n ∈ Icc 1 M, ∑ k ∈ firstK (P^3), ∑ j ∈ firstK (2*k*P),
    ∑ l ∈ firstK (P^3), |piece Q k j l (delta m n) (delta m n) -
      piece Q k j l (delta m n) (delta (anchor H m) (anchor H n))|) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [h.short_eq (mem_Icc.mp hm).2 (mem_Icc.mp hn).2,approxK]
    simp only [nearSum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun _ _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
  rw [sum_comm]
  apply (sum_le_sum fun _ hk => h.k_row hm hk).trans
  rw [sum_const,nsmul_eq_mul,first_card,Nat.cast_pow,le_div_iff₀ h.pp]
  have h₁ : (H:ℝ)*(P:ℝ)^7 ≤ Q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one.le (by decide : 7 ≤ 8))
      (Nat.cast_nonneg H)).trans h.upper
  linarith [mul_le_mul_of_nonneg_left h₁ h.qp.le]

theorem approx_off (hf : BlockZero (cap P) H f) (g : ℕ → ℂ) :
    ‖form M (shortK Q (P^3)) f g‖ ≤ 150*Q^2/P * len M f * len M g := by
  have hs : OpBound M (shortK Q (P^3)-approxK Q P H) (150*Q^2/P) := by
    apply schur_symm (by positivity)
    · intro m n
      simp only [Pi.sub_apply,short_symm Q (P^3) m n,approx_symm Q P H m n]
    exact fun _ hm => h.approx_row hm
  simpa only [form_sub,approx_zero h hf,sub_zero] using hs f g

end Level

end Sieve

end
end EHWindow
