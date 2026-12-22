module

public import Windows.ExactCoeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction

namespace Mix

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # The uniform error in the normal approximation in squared norm -/

theorem mangoldt_average (hN : 0 < N) :
    ∑ d ∈ Icc 1 N, Λ d / d ≤ 2 * Real.log N := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Icc 1 N, 2 * ∑ i ∈ range N, if d ∣ i+1 then Λ d else 0 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hd
      have hp : 0 < d := hl
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
      have h : N ≤ 2*(N/d)*d := by
        have h₁ := Nat.lt_div_mul_add (a:=N) hp
        have h₂ := Nat.le_mul_of_pos_left d (Nat.div_pos hu hp)
        nlinarith
      have h' : (N:ℝ) ≤ 2*((N/d:ℕ):ℝ)*d := by exact_mod_cast h
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right h' (ArithmeticFunction.vonMangoldt_nonneg (n:=d))]
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      have he (i : ℕ) (hi : i ∈ range N) :
          ∑ d ∈ Icc 1 N, (if d ∣ i+1 then Λ d else 0) ≤ Real.log N := by
        have he : (Icc 1 N).filter (fun d => d ∣ i+1) = (i+1).divisors := by
          ext d
          rw [mem_filter,mem_Icc,Nat.mem_divisors]
          refine ⟨fun h => ⟨h.2,Nat.succ_ne_zero _⟩,fun h => ⟨⟨?_,?_⟩,h.1⟩⟩
          · exact Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _)
          · exact (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans (mem_range.mp hi)
        rw [← sum_filter,he,ArithmeticFunction.vonMangoldt_sum]
        exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_range.mp hi))
      refine (mul_le_mul_of_nonneg_left (sum_le_sum he) zero_le_two).trans_eq ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      ring

theorem buffer_one (L : ℕ) : 1 ≤ buffer L :=
  Real.one_le_rpow (X_one _) (by norm_num)

theorem log_buffer (L : ℕ) : Real.log (buffer L) = 1.3*L := by
  rw [buffer,exp_scale,Real.log_exp]

theorem factor_mass (hL : 0 < L) :
    ∑ n ∈ moduli (buffer L), factor L n ^ 2 ≤ 4*L := by
  have he (n) (hn : n ∈ moduli (buffer L)) : factor L n^2 ≤ 1.3 * (Λ n/n) := by
    obtain ⟨hn₀,hn₁⟩ := mem_moduli.mp hn
    have hh := ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hn₀) hn₁)
    rw [log_buffer] at hh
    rw [factor_sq,div_mul_eq_div_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by
      nlinarith [mul_le_mul_of_nonneg_right hh
        (ArithmeticFunction.vonMangoldt_nonneg (n:=n))])) (Nat.cast_nonneg _)
  have hk := Nat.floor_pos.mpr (buffer_one L)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hk)
    (Nat.floor_le (buffer_pos L).le)
  rw [log_buffer] at hl
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum,moduli]
  linarith [mangoldt_average hk,Nat.cast_nonneg (α:=ℝ) L]

theorem normal_mass (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      mass (moduli (buffer L)) (exactCoeff b L t - gaussianCoeff b L t) ≤ C/L := by
  obtain ⟨C,hC,h⟩ := amplitude_approx hb
  refine ⟨4*C^2,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L he hL t
  refine le_trans (b:=(∑ n ∈ moduli (buffer L), factor L n ^ 2) * (C/L)^2) ?_ ?_
  · rw [sum_mul]
    refine sum_le_sum fun n hn => ?_
    have hp := (mem_moduli.mp hn).1
    rw [Pi.sub_apply,exact_eq hL hp,gaussianCoeff,← sub_mul,← mul_sub,norm_mul,cis_norm,mul_one,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (factor_nn _ _),mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he n hp) 2)
      (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_right (factor_mass hL) (sq_nonneg _)).trans_eq (by field_simp)


end Mix

end
end EHWindow
