module

public import Windows.Telescope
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

/-! # The initial value of P in the asymptotic large sieve -/

def initial (Q V : ℝ) : ℕ := ⌈2+2*V/Q⌉₊

theorem initial_lower (hq₀ : 1 ≤ Q) (hv : 0 ≤ V) :
    2 ≤ initial Q V ∧ (padded Q V:ℝ) ≤ Q*initial Q V := by
  have hq : 0 < Q := by linarith
  have h : 2+2*V/Q ≤ (initial Q V:ℝ) := Nat.le_ceil _
  have hb : (2:ℝ) ≤ initial Q V := by linarith [show 0 ≤ 2*V/Q by positivity]
  refine ⟨by exact_mod_cast hb,?_⟩
  have hh := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at hh
  have hn := padded_short (Q:=Q) (by linarith) V
  rcases max_choice Q V with he | he <;> rw [he] at hn <;> linarith

theorem initial_bound (hq : 0 < Q) (hv : 0 ≤ V) :
    (initial Q V:ℝ) ≤ 3+2*(V/Q) := by
  apply (Nat.ceil_lt_add_one (a:=2+2*V/Q) (by positivity)).le.trans_eq
  ring

theorem initial_level :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1.001:ℝ) →
      Level Q (padded Q V) (initial Q V) (stepH Q (initial Q V)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.9)).eventually
      (eventually_ge_atTop ((5:ℝ)^100))] with Q hq h V hv hu
  have qp : 0 < Q := by linarith
  have hvp : 0 ≤ V := by linarith
  obtain ⟨h₁,h₂⟩ := initial_lower hq hvp
  apply padded_level h₁ _ h₂
  have h₃ : V/Q ≤ Q^(0.001:ℝ) := by
    apply (div_le_iff₀ qp).mpr
    convert hu using 1
    rw [show (1.001:ℝ) = 0.001 + 1 by norm_num,Real.rpow_add qp,Real.rpow_one]
  have h₄ : (initial Q V:ℝ) ≤ 5*Q^(0.001:ℝ) := by
    linarith [initial_bound qp hvp,Real.one_le_rpow hq (by norm_num : (0:ℝ)≤0.001)]
  apply (pow_le_pow_left₀ (by positivity) h₄ 100).trans
  rw [mul_pow,← Real.rpow_mul_natCast qp.le]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by
    rw [← Real.rpow_add qp]
    norm_num)

def mainCost := 6*(106000+2186*primeCost)

theorem mainCost_pos : 0 < mainCost := by unfold mainCost; linarith [primeCost_nn]

theorem initial_cost (hq : 0 < Q) (hv : 0 ≤ V) :
    budget (initial Q V) + 66*primeCost*Real.log (2*(initial Q V:ℝ)) ≤
      mainCost * Real.log (2+V/Q) := by
  have hp : (2:ℝ) ≤ initial Q V := by
    have hh := Nat.le_ceil (2+2*V/Q)
    exact le_trans (by linarith [show 0 ≤ 2*V/Q by positivity]) hh
  have hp' : (0:ℝ) < initial Q V := by linarith
  have hx : 2 ≤ 2+V/Q := le_add_of_nonneg_right (by positivity)
  have he : 8*(initial Q V:ℝ) ≤ (2+V/Q)^6 := by
    have hh := pow_le_pow_left₀ zero_le_two hx 5
    rw [pow_succ]
    nlinarith [initial_bound hq hv, mul_le_mul_of_nonneg_right hh (show 0 ≤ 2+V/Q by positivity)]
  have he' := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at he'
  have hl := Real.log_le_log (show (0:ℝ)<2*initial Q V by positivity)
    (show (2:ℝ)*initial Q V ≤ 8*initial Q V by linarith)
  have h₁ := Real.log_nonneg (show (1:ℝ) ≤ 8*initial Q V by linarith)
  have hc := primeCost_nn
  unfold budget mainCost
  refine (add_le_add_left (div_le_self (by positivity) (show (1:ℝ) ≤ initial Q V by linarith)) _).trans ?_
  push_cast at he'
  linarith [mul_le_mul_of_nonneg_left (hl.trans he') hc, mul_le_mul_of_nonneg_left he' hc]


theorem padded_sieve :
    ∀ᶠ Q : ℝ in atTop, ∀ V : ℝ, 1 ≤ V → V ≤ Q^(1.001:ℝ) →
      ∀ f g : ℕ → ℂ, PrimeSupported Q (padded Q V) f → PrimeSupported Q (padded Q V) g →
      ‖form (padded Q V) (bigK Q) f g‖ ≤
        mainCost * Real.log (2+V/Q) * unitCost Q (padded Q V) f g := by
  filter_upwards [initial_level] with Q h V hv hu f g hf hg
  have hh := h V hv hu
  exact (padded_prime_bound hh hf hg).trans
    (mul_le_mul_of_nonneg_right (initial_cost hh.qp (by linarith)) (unitCost_nn hh.q.le _ _ _))

end Sieve

end
end EHWindow
