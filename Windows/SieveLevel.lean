module

public import Windows.LocalSieve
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
variable {P : ℕ}

/-! # The admissible blocks in (11.1)

The projections and estimates work for any integral P and compatible
block length in the indicated ranges. Powers of two give a nested chain.
-/

structure Level (Q : ℝ) (M P H : ℕ) : Prop where
  two : 2 ≤ P
  small : (P:ℝ)^100 ≤ Q
  long : Q ≤ M
  short : (M:ℝ) ≤ Q*P
  dvd : H ∣ M
  lower : Q ≤ 2*H*(P:ℝ)^8
  upper : (H:ℝ)*(P:ℝ)^8 ≤ Q

def cap (P : ℕ) := 2*P^7
def projectP (P H : ℕ) := project (cap P) H

namespace Level
variable (h : Level Q M P H)
include h

theorem p : 0 < P := by have := h.two; omega
theorem preal : (2:ℝ) ≤ P := by exact_mod_cast h.two
theorem one : (1:ℝ) < P := by linarith [h.preal]
theorem pp : (0:ℝ) < P := by linarith [h.one]
theorem q : 1 < Q := (h.one.trans_le (le_self_pow₀ h.one.le (by decide : 100≠0))).trans_le h.small
theorem qp : 0 < Q := zero_lt_one.trans h.q
theorem mp : 0 < M := by exact_mod_cast h.qp.trans_le h.long
theorem hp : 0 < H := Nat.pos_of_dvd_of_pos h.dvd h.mp
theorem cap_pos : 1 < cap P := by
  have he := Nat.pow_pos h.p (n:=7)
  unfold cap
  omega

theorem room : 2*((cap P * ⌊Q^(1/10:ℝ)⌋₊:ℕ):ℝ)^4 ≤ H := by
  have hp := h.pp
  have hq := h.qp
  have h₁ : (64:ℝ) ≤ (P:ℝ)^24 := by
    exact (show (64:ℝ) ≤ 2^24 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h.preal _)
  have h₂ : (P:ℝ)^60 ≤ Q^(3/5:ℝ) := by
    have hu := Real.rpow_le_rpow (by positivity) h.small (by norm_num : (0:ℝ) ≤ 3/5)
    rw [← Real.rpow_natCast_mul hp.le] at hu
    norm_num at hu
    exact hu
  have h₃ : Q^(3/5:ℝ) * (Q^(1/10:ℝ))^4 = Q := by
    rw [← Real.rpow_mul_natCast hq.le,← Real.rpow_add hq]
    norm_num
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*(P:ℝ)^8 by positivity)
  rw [Nat.cast_mul,cap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 2*(2*(P:ℝ)^7 * Q^(1/10:ℝ))^4 * (2*(P:ℝ)^8) := by
      gcongr; exact Nat.floor_le (by positivity)
    _ = (64*(P:ℝ)^36) * (Q^(1/10:ℝ))^4 := by ring
    _ ≤ ((P:ℝ)^24 * (P:ℝ)^36) * (Q^(1/10:ℝ))^4 := by gcongr
    _ ≤ Q^(3/5:ℝ) * (Q^(1/10:ℝ))^4 := by rw [← pow_add]; gcongr
    _ ≤ _ := h₃.le.trans (h.lower.trans_eq (by ring))

theorem log_cost :
    spanCost (cap P) ≤ 60 * ztwo * Real.log (2*(P:ℝ)) := by
  have hp := h.pp
  have hp' := Real.log_nonneg h.one.le
  have h₂ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  unfold spanCost cap
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num) hp.ne']
  push_cast
  rw [mul_comm 60,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ztwo_nn
  linarith

end Level

def PrimeSupported (Q : ℝ) (M : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ n ∈ Icc 1 M, f n ≠ 0 → Nat.Prime n ∧ Q^(2/3:ℝ) < n

def primeCost : ℝ := 2400*ztwo

/-- Lemma 11.2 with an absolute constant. -/
theorem lemma_11_2 (h : Level Q M P H) {f : ℕ → ℂ} (hf : PrimeSupported Q M f) :
    mass (Icc 1 M) (projectP P H f) ≤
      primeCost * (Real.log (2*(P:ℝ)) / Real.log Q) * mass (Icc 1 M) f := by
  have hp := Real.one_lt_rpow h.q (by norm_num : (0:ℝ)<1/10)
  have he := prime_project h.cap_pos hp h.room h.dvd (f:=f) fun n hn hf' =>
    ⟨(hf n hn hf').1,(Real.rpow_le_rpow_of_exponent_le h.q.le
      (by norm_num : (1:ℝ)/10≤2/3)).trans_lt (hf n hn hf').2⟩
  have hl := Real.log_pos h.q
  apply le_of_mul_le_mul_left _ (Real.log_pos hp)
  apply he.trans
  rw [Real.log_rpow h.qp]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.log_cost
    (by norm_num : (0:ℝ) ≤ 4)) (mass_nn _ _)).trans_eq ?_
  unfold primeCost
  field_simp
  ring

end Sieve

end
end EHWindow
