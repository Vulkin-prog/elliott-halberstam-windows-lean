module

public import Windows.ModeCoeff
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

/-! # The translation-invariant kernel and its additive expansion -/

abbrev Kernel := ℕ → ℕ → ℝ

def divTerm (k d m n : ℕ) := if d ∣ delta m n then mu k * φ d else 0
def arith (Q : ℝ) (S : Finset ℕ) : Kernel :=
  fun m n => ∑ k ∈ S, ∑ d ∈ active Q k, divTerm k d m n

def off (A : Kernel) : Kernel := fun m n => if m=n then 0 else A m n

def bigK (Q : ℝ) := off (arith Q (moduli Q))

theorem arith_symm (Q : ℝ) (S : Finset ℕ) (m n : ℕ) : arith Q S m n = arith Q S n m := by
  simp only [arith,divTerm,delta_comm m n]

theorem off_symm {A : Kernel} (h : ∀ m n, A m n = A n m) (m n : ℕ) :
    off A m n = off A n m := by
  rw [off,off,h m n]
  simp only [eq_comm (a:=m)]

theorem bigK_symm (Q : ℝ) (m n : ℕ) : bigK Q m n = bigK Q n m :=
  off_symm (arith_symm Q (moduli Q)) m n

theorem arith_divisors (Q : ℝ) (m n : ℕ) :
    arith Q (moduli Q) m n = ∑ q ∈ band Q, ∑ k ∈ q.divisors, divTerm k (q/k) m n :=
  band_pairs Q (fun k d => divTerm k d m n)

theorem bigK_split (hK : (K:ℝ) ≤ Q) (m n : ℕ) :
    bigK Q m n = off (arith Q (tailK Q K)) m n + off (arith Q (firstK K)) m n := by
  rw [bigK,off,off,off]
  split <;> first | simp only [add_zero] | exact split_K hK (fun k => ∑ d ∈ active Q k, divTerm k d m n)

theorem indicator_spectrum (hd : 0 < d) (hu : d ≤ N) (f : ℚ → ℂ) :
    (∑ x ∈ spectrum N, if x.den ∣ d then f x else 0) = ∑ x ∈ mesh d, f x := by
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  rw [mem_filter,mem_spectrum,mem_mesh hd]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_of_dvd hd h.2).trans hu⟩,h.2⟩⟩

theorem divTerm_additive (hd : 0 < d) (hu : d ≤ N) (k m n : ℕ) :
    (divTerm k d m n:ℂ) =
    ∑ x ∈ spectrum N, (↑(if x.den ∣ d then mu k * ratio d else 0 : ℝ) : ℂ) *
      (conj (tone x m) * tone x n) := by
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul]
  rw [indicator_spectrum hd hu,← mul_sum]
  have he : ∑ x ∈ mesh d, conj (tone x m) * tone x n =
      if d ∣ delta m n then (d:ℂ) else 0 := by
    simpa only [mul_comm (tone _ n),delta_comm n m] using mesh_orthogonal hd n m
  rw [he,divTerm]
  split
  · rw [ratio,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast]
    field_simp
  · simp

theorem arith_expansion (Q : ℝ) (S : Finset ℕ) (m n : ℕ) :
    (arith Q S m n:ℂ) =
    ∑ x ∈ spectrum ⌊Q⌋₊, (modeCoeff Q S x.den:ℂ) * (conj (tone x m) * tone x n) := by
  rw [arith,Complex.ofReal_sum]
  simp only [modeCoeff,Complex.ofReal_sum,sum_mul]
  rw [sum_comm (s:=spectrum _)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm (s:=spectrum _)]
  exact sum_congr rfl fun _ hd => divTerm_additive (active_pos hd)
    (mem_Icc.mp (mem_filter.mp hd).1).2 k m n

end Sieve

end
end EHWindow
