module

public import Windows.PrimeKernel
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

/-! # A single estimate for letting the kernel act on the large primes -/

def large (Q : ℝ) (m : ℕ) := Q^(2/3:ℝ) < m
def price (Q : ℝ) (m : ℕ) := if large Q m then Q/Q^(2/3:ℝ) else Q

def primeK (Q : ℝ) : Kernel :=
  fun m n => if m.Prime ∧ n.Prime then off (exactK Q) m n else 0

def upperK (Q : ℝ) : Kernel :=
  fun m n => if (m.Prime ∧ large Q m) ∧ (n.Prime ∧ large Q n) then bigK Q m n else 0

def errorK (Q : ℝ) : Kernel := primeK Q - upperK Q

theorem price_nn (hq : 0 ≤ Q) (m : ℕ) : 0 ≤ price Q m := by
  unfold price
  split <;> positivity

theorem price_both (hq : 0 < Q) (hm : large Q m) :
    Q/m ≤ price Q m := by
  rw [price,ite_eq_left hm]
  exact div_le_div_of_nonneg_left hq.le (by positivity) (le_of_lt hm)

theorem divisor_price (hq : 0 < Q) (hd : 0 < d)
    (hm : m.Prime) (hn : n.Prime) (he : m ≠ n) (hu : d ∣ delta m n) :
    |(∑ k ∈ active Q d, exactTerm m n k d) -
      (if large Q m ∧ large Q n then ∑ k ∈ active Q d, divTerm k d m n else 0)| ≤
        price Q m + price Q n := by
  split
  · next h =>
      exact (diff_price hq.le hd hm hn he hu).trans
        (add_le_add (price_both hq h.1) (price_both hq h.2))
  · next h =>
      rw [sub_zero]
      apply (complete_price hq.le hd m n).trans
      by_cases hl : large Q m
      · rw [show price Q n = Q from ite_eq_right (fun h' => h ⟨hl,h'⟩)]
        exact le_add_of_nonneg_left (price_nn hq.le _)
      rw [show price Q m = Q from ite_eq_right hl]
      exact le_add_of_nonneg_right (price_nn hq.le _)

theorem error_prime (hq : 0 < Q) (hm : m.Prime) (hn : n.Prime) (he : m ≠ n) :
    |errorK Q m n| ≤ (price Q m + price Q n)*τ (delta m n) := by
  have he' : ((m.Prime ∧ large Q m) ∧ n.Prime ∧ large Q n) ↔ large Q m ∧ large Q n :=
    by simp [hm,hn]
  simp only [errorK,Pi.sub_apply,primeK,upperK,he',ite_eq_left (And.intro hm hn),
    bigK,off,ite_eq_right he,arith,exactK]
  rw [band_pairs_swap Q (fun k d => divTerm k d m n),
    ← sum_const_zero (s:=moduli Q) (M:=ℝ),← sum_ite_irrel,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  let T := (moduli Q).filter (· ∣ delta m n)
  have ht : T ⊆ (delta m n).divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,(delta_pos he).ne'⟩
  have hh : (T.card:ℝ) ≤ τ (delta m n) := Nat.cast_le.mpr (card_le_card ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (add_nonneg (price_nn hq.le _) (price_nn hq.le _)))
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  unfold T
  rw [sum_filter]
  refine sum_le_sum fun d hd => ?_
  by_cases hu : d ∣ delta m n
  · rw [ite_eq_left hu]
    exact divisor_price hq (mem_moduli.mp hd).1 hm hn he hu
  simp [exactTerm,divTerm,hu]

theorem error_bound (hq : 0 < Q) (m n : ℕ) :
    |errorK Q m n| ≤ (price Q m + price Q n)*τ (delta m n) := by
  have z := mul_nonneg (add_nonneg (price_nn hq.le m) (price_nn hq.le n)) (τ_nn (delta m n))
  by_cases hm : m.Prime
  · by_cases hn : n.Prime
    · by_cases he : m=n
      · subst n
        simpa [errorK,primeK,upperK,off,bigK] using z
      exact error_prime hq hm hn he
    simpa [errorK,primeK,upperK,hn] using z
  simpa [errorK,primeK,upperK,hm] using z


end Sieve

end
end EHWindow
