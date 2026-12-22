module

public import Windows.Tones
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

/-! # Exact additive coefficients of the arithmetical kernel -/

open ArithmeticFunction

def mu (d : ℕ) := (moebius d:ℝ)
def ratio (d : ℕ) := φ d / d

theorem mu_le (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast abs_moebius_le_one

theorem ratio_nn (d : ℕ) : 0 ≤ ratio d := div_nonneg (φ_nn _) (Nat.cast_nonneg _)

theorem ratio_le (d : ℕ) : ratio d ≤ 1 :=
  div_le_one_of_le₀ (φ_le _) (Nat.cast_nonneg _)

theorem totient_expand (hd : 0 < d) :
    φ d = ∑ l ∈ d.divisors, mu l * ((d/l:ℕ):ℝ) := by
  have he (n : ℕ) (_ : 0 < n) : ∑ l ∈ n.divisors, φ l = (n:ℝ) := by
    simp only [φ,← Nat.cast_sum,Nat.sum_totient]
  rw [← Nat.sum_divisorsAntidiagonal (fun l a => mu l * (a:ℝ))]
  exact (sum_eq_iff_sum_mul_moebius_eq.mp he d hd).symm

theorem ratio_expand (hd : 0 < d) :
    ratio d = ∑ l ∈ d.divisors, mu l / l := by
  rw [ratio,totient_expand hd,sum_div]
  refine sum_congr rfl fun l hl => ?_
  have hpos := Nat.pos_of_mem_divisors hl
  have hp : (0:ℝ)<l := by positivity
  have he : ((d/l:ℕ):ℝ)*l = d := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hl)
  rw [div_eq_div_iff (by positivity) hp.ne',mul_assoc,he]

theorem ratio_mul (h : c.Coprime d) : ratio (c*d) = ratio c * ratio d := by
  simp only [ratio,φ,Nat.totient_mul h,Nat.cast_mul,div_mul_div_comm]

theorem ratio_repeat (hp : 0 < m) (h : m ∣ n) : ratio (m*n) = ratio n := by
  rw [ratio,ratio,φ,φ,Nat.totient_mul_of_dvd h,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_left _ _ (by positivity)]

def relative (c j : ℕ) := if c.Coprime j then ratio c * (mu j / j) else 0

theorem relative_sum (c : ℕ) (n : ℕ) (hn : 0 < n) :
    ∑ j ∈ n.divisors, relative c j = ratio (c*n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : c.Coprime n
    · rw [ratio_mul h,ratio_expand hn,mul_sum]
      exact sum_congr rfl fun _ hj => ite_eq_left
        (Nat.Coprime.of_dvd_right (Nat.dvd_of_mem_divisors hj) h)
    obtain ⟨p,hp,hpc,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨a,rfl⟩ := hpn
    have ha := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    have he := ih a (by nlinarith [hp.one_lt]) ha
    rw [mul_left_comm c p,ratio_repeat hp.pos (dvd_mul_of_dvd_left hpc _),← he]
    refine (sum_subset (Nat.divisors_subset_of_dvd hn.ne' (dvd_mul_left a p)) ?_).symm
    intro j hj hj'
    unfold relative
    apply ite_eq_right
    intro hc
    exact hj' (Nat.mem_divisors.mpr
      ⟨(Nat.Coprime.of_dvd_left hpc hc).symm.dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_divisors hj),ha.ne'⟩)

theorem relative_exact (c : ℕ) (hn : 0 < n) :
    ∑ k ∈ n.divisors, mu k * ratio (c*(n/k)) = relative c n := by
  rw [← Nat.sum_divisorsAntidiagonal (fun k a => mu k * ratio (c*a))]
  exact sum_eq_iff_sum_mul_moebius_eq.mp (relative_sum c) n hn

theorem relative_le (c j : ℕ) : |relative c j| ≤ 1/(j:ℝ) := by
  rw [relative]
  split
  · rw [abs_mul,abs_div,abs_of_nonneg (ratio_nn _),Nat.abs_cast]
    exact (mul_le_mul (ratio_le _) (div_le_div_of_nonneg_right
      (mu_le _) (Nat.cast_nonneg _)) (by positivity) zero_le_one).trans_eq (one_mul _)
  · rw [abs_zero]; positivity

end Sieve

end
end EHWindow
