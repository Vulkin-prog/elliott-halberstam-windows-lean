module

public import Windows.ChangeDivisor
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

/-! # The two jumps in the complementary-divisor weight -/

def slopeCost (Q : ℝ) (H k j u : ℕ) :=
  2*H/(j:ℝ) + (jump (Q*j/(2*k)) H u + jump (Q*j/k) H u)*(Q/k)

theorem jump_nn (a : ℝ) (H u : ℕ) : 0 ≤ jump a H u := by unfold jump; split <;> norm_num

theorem slopeCost_nn (hQ : 0 ≤ Q) (H k j u : ℕ) : 0 ≤ slopeCost Q H k j u :=
  add_nonneg (by positivity) (mul_nonneg (add_nonneg (jump_nn ..) (jump_nn ..)) (by positivity))

theorem inside_flip (hc : |(u:ℝ)-v| ≤ 2*H) (h : ¬(inside Q k j u ↔ inside Q k j v)) :
    1 ≤ jump (Q*j/(2*k)) H u + jump (Q*j/k) H u := by
  by_cases h₁ : |(u:ℝ)-Q*j/(2*k)| ≤ 2*H
  · rw [jump,ite_eq_left h₁]
    exact le_add_of_nonneg_right (jump_nn ..)
  have h₂ : |(u:ℝ)-Q*j/k| ≤ 2*H := by
    by_contra ht
    rw [abs_le] at hc ht h₁
    unfold inside at h
    push Not at ht h₁
    apply h
    constructor <;> intro hh <;> constructor <;> by_contra! h' <;>
      first | (specialize h₁ (by linarith); linarith) |
        (specialize ht (by linarith); linarith)
  rw [show jump (Q*j/k) H u = 1 from ite_eq_left h₂]
  exact le_add_of_nonneg_left (jump_nn ..)

theorem slope_bound (hj : 0 < j) (hi : inside Q k j u) : (u:ℝ)/j ≤ Q/k := by
  rw [div_le_iff₀ (by positivity),div_mul_eq_mul_div]
  exact hi.2

theorem slope_change (hQ : 0 < Q) (hj : 0 < j)
    (hc : |(u:ℝ)-v| ≤ 2*H) :
    |slope Q k j u - slope Q k j v| ≤ slopeCost Q H k j u := by
  by_cases hi : inside Q k j u ↔ inside Q k j v
  · by_cases hu : inside Q k j u
    · rw [slope,slope,ite_eq_left hu,ite_eq_left (hi.mp hu),← sub_div,abs_div,Nat.abs_cast]
      exact (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (j:ℝ))).trans
        (le_add_of_nonneg_right (mul_nonneg
          (add_nonneg (jump_nn ..) (jump_nn ..)) (by positivity)))
    rw [slope,slope,ite_eq_right hu,ite_eq_right (mt hi.mpr hu),sub_self,abs_zero]
    exact slopeCost_nn hQ.le ..
  have hf := inside_flip hc hi
  refine le_trans (b:=Q/k) ?_ ((le_mul_of_one_le_left (by positivity) hf).trans
    (le_add_of_nonneg_left (by positivity)))
  rw [slope,slope]
  split_ifs with h h'
  · exact (hi (iff_of_true h h')).elim
  · rw [sub_zero,abs_of_nonneg (by positivity)]
    exact slope_bound hj h
  · rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    exact slope_bound hj (by assumption)
  · simp; positivity

theorem piece_change (hQ : 0 < Q) (hj : 0 < j) (hc : |(u:ℝ)-v| ≤ 2*H)
    (k ℓ : ℕ) :
    |piece Q k j ℓ u u - piece Q k j ℓ u v| ≤
      1/(ℓ:ℝ) * slopeCost Q H k j u := by
  unfold piece
  split
  · rw [← mul_sub,abs_mul,abs_mul,abs_div,Nat.abs_cast]
    refine mul_le_mul ?_ (slope_change hQ hj hc) (abs_nonneg _) (by positivity)
    exact (mul_le_mul (mu_le k) (div_le_div_of_nonneg_right (mu_le ℓ) (by positivity))
      (by positivity) zero_le_one).trans_eq (one_mul _)
  · rw [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (slopeCost_nn hQ.le ..)

theorem slopeCost_row (hQ : 0 < Q) (hH : 0 < H) (hm : m ≤ M) (k j : ℕ) :
    ∑ n ∈ Icc 1 M, slopeCost Q H k j (delta m n) ≤
      M*(2*H/(j:ℝ)) + 20*H*(Q/k) := by
  unfold slopeCost
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,← sum_mul,
    sum_add_distrib]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by linarith [jump_sum hm hH (Q*j/(2*k)),jump_sum hm hH (Q*j/k)]) (by positivity))

end Sieve

end
end EHWindow
