module

public import Windows.ZetaTwo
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

/-! # Two iterations of the same summation estimate -/

def QuadModel (f : ℕ → ℝ) (C : ℝ) (k : ℕ) (B : ℝ) :=
  ∀ U : ℝ, 1 ≤ U → |(∑ q ∈ moduli U, f q) - C*U^2| ≤ B*U*(1+Real.log U)^k

theorem id_sum (N : ℕ) : ∑ q ∈ Icc 1 N, (q:ℝ) = N*((N:ℝ)+1)/2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega),ih]
    push_cast
    ring

theorem id_model : QuadModel (fun q => q) (1/2) 0 1 := by
  intro U hu
  have hh := Nat.floor_le (by linarith : 0 ≤ U)
  rw [moduli,id_sum,pow_zero,mul_one,one_mul,abs_le]
  constructor
  · nlinarith [Nat.lt_floor_add_one U]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) ⌊U⌋₊]

theorem conv_identity {f g : ℕ → ℝ}
    (h : ∀ q : ℕ, 0 < q → g q = ∑ k ∈ q.divisors, mu k * f (q/k)) (U : ℝ) :
    ∑ q ∈ moduli U, g q = ∑ d ∈ moduli U, mu d * ∑ k ∈ moduli (U/d), f k := by
  rw [sum_congr rfl (fun q hq => h q (mem_moduli.mp hq).1),
    sum_hyperbola (Subset.refl (moduli U)) (fun d k => mu d * f k),sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_moduli.mp hd).1
  rw [← sum_filter,mul_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  rw [mem_filter]
  constructor
  · intro hk
    have hu := (mem_moduli.mp hk.2).2
    rw [Nat.cast_mul] at hu
    exact mem_moduli.mpr ⟨(mem_moduli.mp hk.1).1,(le_div_iff₀' (by positivity)).mpr hu⟩
  · intro hk
    obtain ⟨hk',hu⟩ := mem_moduli.mp hk
    have hh : d*k ∈ moduli U := mem_moduli.mpr ⟨by positivity,by
      rw [Nat.cast_mul]
      exact (le_div_iff₀' (by positivity)).mp hu⟩
    exact ⟨divisor_mem hh (dvd_mul_left ..),hh⟩

theorem model_step {f g : ℕ → ℝ}
    (h : ∀ q : ℕ, 0 < q → g q = ∑ d ∈ q.divisors, mu d * f (q/d))
    (hf : QuadModel f C k B) (hc : |C| ≤ 1) (hb : 0 ≤ B) :
    QuadModel g (C/ztwo) (k+1) (B+2) := by
  intro U hu
  have hp : 0 < U := by linarith
  have hl := Real.log_nonneg hu
  let D := 1+Real.log U
  have hd : 1 ≤ D := le_add_of_nonneg_right hl
  have hd' : 0 ≤ D := by linarith
  let a := (∑ d ∈ moduli U, muWeight d)*C*U^2
  have h₁ : |(∑ q ∈ moduli U, g q)-a| ≤ B*U*D^(k+1) := by
    unfold a
    rw [conv_identity h,sum_mul,sum_mul,← sum_sub_distrib,pow_succ D,← mul_assoc]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (harmonic_le hu) (by positivity)))
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    obtain ⟨hp',hu'⟩ := mem_moduli.mp hd
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hp'
    have h₀ : 1 ≤ U/d := (one_le_div (by positivity)).mpr hu'
    have hlog := Real.log_le_log (by positivity) (div_le_self hp.le hd')
    rw [show muWeight d*C*U^2 = mu d*(C*(U/d)^2) by unfold muWeight; ring,
      ← mul_sub,abs_mul]
    refine ((mul_le_of_le_one_left (abs_nonneg _) (mu_le d)).trans (hf _ h₀)).trans ?_
    rw [show B*U*D^k*(1/d) = B*(U/d)*D^k by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [Real.log_nonneg h₀]) (add_le_add_right hlog 1) k) (by positivity)
  have h₂ : |a - C/ztwo*U^2| ≤ 2*U := by
    rw [show a - C/ztwo*U^2 =
      ((∑ d ∈ moduli U, muWeight d)-1/ztwo)*C*U^2 by unfold a; ring,
      abs_mul,abs_mul,abs_of_nonneg (sq_nonneg U)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (muWeight_tail hu) hc
      (abs_nonneg _) (by positivity)) (sq_nonneg U)).trans_eq ?_
    field_simp
  have h₃ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=k+1) hd)
    (show 0 ≤ 2*U by positivity)
  refine (abs_sub_le _ a _).trans ((add_le_add h₁ h₂).trans ?_)
  change _ ≤ (B+2)*U*D^(k+1)
  linarith


end Sieve

end
end EHWindow
