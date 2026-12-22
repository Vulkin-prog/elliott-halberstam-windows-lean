module

public import Windows.PowerKernel
public import Windows.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction.Omega
open ArithmeticFunction
variable {n q L k : ℕ} {U A : ℝ} {S : Finset ℕ}

/-! # Multiplicities in q and in its totient -/

theorem omega_ge_distinct (n : ℕ) : n.primeFactors.card ≤ Ω n :=
  List.toFinset_card_le _

theorem two_pow_omega (hn : 0 < n) : 2^Ω n ≤ n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp
  | prime p hp => simpa [cardFactors_apply_prime hp] using hp.two_le
  | mul m n hm h =>
    have hp := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne')
    have hq := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    rw [cardFactors_mul hp.ne' hq.ne',pow_add]
    exact Nat.mul_le_mul (hm hp) (h hq)

theorem τ_prime {p : ℕ} (hp : p.Prime) : τ p = 2 := by
  simp [τ,hp.divisors,hp.ne_one.symm]

theorem τ_le_omega (n : ℕ) : τ n ≤ 2 ^ Ω n := by
  induction n using Nat.recOnMul with
  | zero => simp [τ]
  | one => simp [τ]
  | prime p hp => simp [τ_prime hp,cardFactors_apply_prime hp]
  | mul m n hm h =>
    by_cases hz : m*n = 0
    · simp [hz,τ]
    rw [cardFactors_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz),pow_add]
    exact (τ_mul_le _ _).trans (mul_le_mul hm h (τ_nn _) (by positivity))

theorem τ_squarefree (h : Squarefree n) : τ n = 2 ^ Ω n := by
  rw [← cardDistinctFactors_eq_cardFactors_iff_squarefree h.ne_zero |>.mpr h,
    cardDistinctFactors_eq_card_primeFactors,τ,Nat.card_divisors h.ne_zero,Nat.cast_prod,
    ← prod_const]
  exact prod_congr rfl fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree h
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    norm_num

theorem omega_totient (hn : 0 < n) :
    Ω n.totient + n.primeFactors.card = Ω n + ∑ p ∈ n.primeFactors, Ω (p-1) := by
  have hp (p) (h : p ∈ n.primeFactors) := (Nat.prime_of_mem_primeFactors h).one_lt
  have h₁ (p) (h : p ∈ n.primeFactors) : p ≠ 0 := (one_pos.trans (hp p h)).ne'
  have h₂ (p) (h : p ∈ n.primeFactors) : p-1 ≠ 0 := (Nat.sub_pos_of_lt (hp p h)).ne'
  have he := congrArg (fun m => Ω m) (Nat.totient_mul_prod_primeFactors n)
  rw [cardFactors_mul (Nat.totient_pos.mpr hn).ne' (prod_ne_zero_iff.mpr h₁),
    cardFactors_mul hn.ne' (prod_ne_zero_iff.mpr h₂),omega_prod _ _ h₁,
    omega_prod _ _ h₂] at he
  have eq : ∑ p ∈ n.primeFactors, Ω p = n.primeFactors.card := by
    rw [sum_congr rfl (g:=fun _ => 1)
      (fun p hp => cardFactors_apply_prime (Nat.prime_of_mem_primeFactors hp))]
    simp
  rwa [eq] at he

theorem omega_le_totient (hn : 0 < n) : Ω n ≤ Ω n.totient + 1 := by
  have h := omega_totient hn
  have h' : (n.primeFactors.erase 2).card ≤ ∑ p ∈ n.primeFactors, Ω (p-1) := by
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, (1:ℕ) := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, Ω (p-1) := by
        refine sum_le_sum fun p hmem => ?_
        obtain ⟨hne,hp⟩ := mem_erase.mp hmem
        have := (Nat.prime_of_mem_primeFactors hp).two_le
        exact cardFactors_pos_iff_one_lt.mpr (by omega)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => Nat.zero_le _
  by_cases hh : 2 ∈ n.primeFactors
  · rw [card_erase_of_mem hh] at h'
    omega
  · rw [erase_eq_of_notMem hh] at h'
    omega

end
end EHWindow
