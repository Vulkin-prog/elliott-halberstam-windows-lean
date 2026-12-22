module

public import Windows.NormalWeight
public import Windows.PrimeEstimate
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

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # The oscillating prime sum at arbitrary real endpoints -/

def densityTerm (L p : ℕ) : ℝ := Real.log p ^ 2 / (L*(p:ℝ))

def gSum (a b : ℝ) (L : ℕ) (w x y : ℝ) : ℂ :=
  ∑ p ∈ primes x y, (densityTerm L p:ℂ) * normalTerm a w (z b L p)

theorem gSum_abel (a b : ℝ) (L : ℕ) (w x y : ℝ) :
    gSum a b L w x y = ∑ n ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, wt a b L w n*logPrime n := by
  rw [gSum,primes,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  unfold logPrime
  split
  · unfold wt densityTerm
    push_cast
    ring
  · rw [mul_zero]

theorem terminal_cost (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, 2/lo b L * (4*hi b L^(0.6:ℝ)) ≤ 1 := by
  filter_upwards [margin_one hb 8 0] with L hL
  rw [Real.rpow_zero,mul_one] at hL
  rw [div_mul_eq_mul_div,div_le_iff₀ (lo_pos b L)]
  linarith

theorem integral_cost (ha : 0 < a) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ x y : ℝ, lo b L ≤ x → y ≤ hi b L →
      ((5+2*a)*(L:ℝ)^(max 1 B)/lo b L^2) * (4*hi b L^(0.6:ℝ)) * (y-x) ≤ 1 := by
  filter_upwards [margin_two hb (4*(5+2*a)) (max 1 B)] with L hL x y hx hy
  have hp := hi_pos b L
  have h₀ := lo_pos b L
  refine (mul_le_mul_of_nonneg_left (show y-x ≤ hi b L by linarith) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [show (1.6:ℝ)=0.6+1 by norm_num,Real.rpow_add hp,Real.rpow_one] at hL
  linarith

theorem normal_pnt (ha : 0 < a) (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ w : ℝ, |w| ≤ (L:ℝ)^B → ∀ x y : ℝ,
      lo b L ≤ x → x ≤ y → y ≤ hi b L →
      ‖gSum a b L w x y - (∫ t in x..y, wt a b L w t)‖ ≤ 3 := by
  filter_upwards [terminal_cost hb,integral_cost ha hb B,
    (hi_tends hb).eventually pnt_bound,eventually_gt_atTop 0]
    with L h₁ h₂ h₃ hL w hw x y hx hxy hy
  have hp := (lo_pos b L).trans_le hx
  have hm (t : ℝ) (ht : t ∈ Set.Icc x y) : t ∈ Set.Icc (lo b L) (hi b L) :=
    ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hd (t) (ht : t ∈ Set.Icc x y) :=
    (wt_hasDeriv (hp.trans_le ht.1) hL a b w).differentiableAt
  rw [gSum_abel]
  refine (abel_comparison hp.le hxy hd (wt_deriv_cts hp hL a b w y).integrableOn_Icc
    (fun t ht => wt_bound ha hb hL (hm _ ht) w)
    (fun t ht => wt_deriv_bound ha hb hL (hm _ ht) hw)
    (fun t ht => h₃ t ⟨(lo_one hb _).trans (hm _ ht).1,(hm _ ht).2⟩)).trans ?_
  linarith [h₂ _ _ hx hy]


end Mix

end
end EHWindow
