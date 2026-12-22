module

public import Windows.RelativeTotient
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

/-! # The sharp conductor band -/

def band (Q : ℝ) := (moduli Q).filter fun n : ℕ => Q/2 < n
def active (Q : ℝ) (k : ℕ) := (moduli Q).filter fun d => k*d ∈ band Q

theorem band_subset (Q : ℝ) : band Q ⊆ moduli Q := filter_subset ..

theorem mem_band : n ∈ band Q ↔ (0 < n ∧ (n:ℝ) ≤ Q) ∧ Q/2 < n := by
  rw [band,mem_filter,mem_moduli]

theorem band_pos (hn : n ∈ band Q) : 0 < n := (mem_band.mp hn).1.1

theorem mem_active : d ∈ active Q k ↔ k*d ∈ band Q := by
  rw [active,mem_filter]
  exact ⟨And.right,fun h => ⟨divisor_mem (band_subset _ h) (dvd_mul_left ..),h⟩⟩

theorem active_pos (hd : d ∈ active Q k) : 0 < d :=
  (mem_moduli.mp (mem_filter.mp hd).1).1

theorem active_k (hd : d ∈ active Q k) : k ∈ moduli Q :=
  divisor_mem (band_subset _ (mem_active.mp hd)) (dvd_mul_right ..)

theorem active_lb (hd : d ∈ active Q k) : Q < 2*(k:ℝ)*d := by
  have hh := (mem_band.mp (mem_active.mp hd)).2
  rw [Nat.cast_mul] at hh
  linarith

theorem active_ub (hd : d ∈ active Q k) : (k:ℝ)*d ≤ Q := by
  rw [← Nat.cast_mul]
  exact (mem_band.mp (mem_active.mp hd)).1.2

theorem active_subset (Q : ℝ) (k : ℕ) : active Q k ⊆ moduli (Q/k) := by
  intro d hd
  have hk := (mem_moduli.mp (active_k hd)).1
  exact mem_moduli.mpr ⟨active_pos hd,(le_div_iff₀' (by positivity)).mpr (active_ub hd)⟩

theorem quotient_member (hn : n ∈ moduli U) (hc : c ∣ n) : n/c ∈ moduli (U/c) := by
  have hh := divisor_mem hn hc
  have hc' := (mem_moduli.mp hh).1
  have h := divisor_mem hn (Nat.div_dvd_of_dvd hc)
  exact mem_moduli.mpr ⟨(mem_moduli.mp h).1,by
    rw [Nat.cast_div_charZero hc]
    exact div_le_div_of_nonneg_right (mem_moduli.mp hn).2 (by positivity)⟩

theorem multiples_bound {s : Finset ℕ} (hU : 0 ≤ U) (hs : s ⊆ moduli U)
    (hc : ∀ n ∈ s, c ∣ n) : (s.card:ℝ) ≤ U/c := by
  refine le_trans ?_ (moduli_size (by positivity : 0 ≤ U/c) (Subset.refl _))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun n => n/c) (fun n hn => quotient_member (hs hn) (hc _ hn)) ?_
  intro m hm n hn he
  exact (Nat.div_mul_cancel (hc _ hm)).symm.trans
    ((congrArg (· * c) he).trans (Nat.div_mul_cancel (hc _ hn)))

theorem band_pairs {A : Type*} [AddCommMonoid A] (Q : ℝ) (f : ℕ → ℕ → A) :
    (∑ k ∈ moduli Q, ∑ d ∈ active Q k, f k d) =
      ∑ q ∈ band Q, ∑ k ∈ q.divisors, f k (q/k) := by
  rw [sum_hyperbola (band_subset Q),sum_filter,sum_product]
  exact sum_congr rfl fun _ _ => by rw [active,sum_filter]

theorem band_pairs_swap {A : Type*} [AddCommMonoid A] (Q : ℝ) (f : ℕ → ℕ → A) :
    (∑ k ∈ moduli Q, ∑ d ∈ active Q k, f k d) =
      ∑ d ∈ moduli Q, ∑ k ∈ active Q d, f k d := by
  simp only [active,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by rw [mul_comm k d]

end Sieve

end
end EHWindow
