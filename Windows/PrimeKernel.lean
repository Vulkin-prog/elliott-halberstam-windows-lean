module

public import Windows.InitialLevel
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

/-! # The coprimality restriction at prime arguments -/

def cop (m n q : ℕ) := m.Coprime q ∧ n.Coprime q

def exactTerm (m n k d : ℕ) := if cop m n (k*d) then divTerm k d m n else 0
def exactK (Q : ℝ) : Kernel :=
  fun m n => ∑ d ∈ moduli Q, ∑ k ∈ active Q d, exactTerm m n k d

theorem exactK_divisors (Q : ℝ) (m n : ℕ) :
    exactK Q m n = ∑ q ∈ band Q,
      if cop m n q then ∑ k ∈ q.divisors, divTerm k (q/k) m n else 0 := by
  rw [exactK,← band_pairs_swap Q (exactTerm m n), band_pairs]
  refine sum_congr rfl fun q _ => ?_
  rw [← sum_const_zero (s:=q.divisors) (M:=ℝ),← sum_ite_irrel]
  exact sum_congr rfl fun k hk => by
    rw [exactTerm,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)]

theorem distinct_coprime_d (hm : m.Prime) (hn : n.Prime) (he : m ≠ n)
    (hd : d ∣ delta m n) : m.Coprime d := by
  rw [hm.coprime_iff_not_dvd]
  intro h
  have hh := ((dvd_delta.mp hd).dvd_iff h).mpr (dvd_refl _)
  exact he ((Nat.prime_dvd_prime_iff_eq hm hn).mp hh)

theorem exactTerm_le (k d m n : ℕ) : |exactTerm m n k d| ≤ d := by
  have he : |mu k * φ d| ≤ d := by
    rw [abs_mul,abs_of_nonneg (φ_nn _)]
    exact (mul_le_of_le_one_left (φ_nn _) (mu_le k)).trans (φ_le _)
  unfold exactTerm divTerm
  split_ifs <;> first | exact he | simp

theorem complete_price (hq : 0 ≤ Q) (hd : 0 < d) (m n : ℕ) :
    |∑ k ∈ active Q d, exactTerm m n k d| ≤ Q := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum
    (fun k _ => exactTerm_le k d m n)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (le_div_iff₀ (by positivity)).mp
    (moduli_size (by positivity) (active_subset Q d))

theorem multiple_price (hq : 0 ≤ Q) (hd : 0 < d) (m : ℕ) :
    (∑ k ∈ active Q d, if m ∣ k then (d:ℝ) else 0) ≤ Q/m := by
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have he := multiples_bound (c:=m) (by positivity : 0 ≤ Q/d)
    ((filter_subset (m ∣ ·) (active Q d)).trans (active_subset Q d))
    (fun _ hk => (mem_filter.mp hk).2)
  rw [div_right_comm] at he
  exact (le_div_iff₀ (by positivity)).mp he

theorem diff_price (hq : 0 ≤ Q) (hd : 0 < d)
    (hm : m.Prime) (hn : n.Prime) (he : m ≠ n) (hu : d ∣ delta m n) :
    |(∑ k ∈ active Q d, exactTerm m n k d) - (∑ k ∈ active Q d, divTerm k d m n)| ≤
      Q/m + Q/n := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    (add_le_add (multiple_price hq hd m) (multiple_price hq hd n)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases hc : cop m n (k*d)
  · rw [exactTerm,ite_eq_left hc,sub_self,abs_zero]
    split_ifs <;> positivity
  have hl : m ∣ k ∨ n ∣ k := by
    by_contra! h
    exact hc ⟨(hm.coprime_iff_not_dvd.mpr h.1).mul_right (distinct_coprime_d hm hn he hu),
      (hn.coprime_iff_not_dvd.mpr h.2).mul_right
        (distinct_coprime_d hn hm he.symm (by rw [delta_comm]; exact hu))⟩
  rw [exactTerm,ite_eq_right hc,zero_sub,abs_neg,divTerm,ite_eq_left hu,abs_mul,abs_of_nonneg (φ_nn _)]
  refine ((mul_le_of_le_one_left (φ_nn _) (mu_le k)).trans (φ_le _)).trans ?_
  rcases hl with h | h <;> rw [ite_eq_left h] <;> split <;> simp


end Sieve

end
end EHWindow
