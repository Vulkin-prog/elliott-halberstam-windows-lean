module

public import Windows.PrimeForms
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

/-! # Theorem 10.1 in the first edition -/

def energy (Q : ℝ) (F : Family) : ℝ :=
  ∑ q ∈ band Q, ∑ χ ∈ prim q, ‖F q χ‖^2

theorem norm_sq_complex (z : ℂ) : (↑(‖z‖^2 : ℝ):ℂ) = z * conj z := by
  rw [Complex.mul_conj,Complex.sq_norm]

theorem energy_eq (Q : ℝ) (F : Family) : (energy Q F : ℂ) = corr Q F F := by
  simp only [energy,corr,Complex.ofReal_sum,norm_sq_complex]

theorem diag_eq (Q : ℝ) (S : Finset ℕ) (f : ℕ → ℂ) :
    diag Q S f f = ↑(∑ m ∈ S, ‖f m‖^2 * count Q m) := by
  simp only [diag,Complex.ofReal_sum,Complex.ofReal_mul,norm_sq_complex]
  exact sum_congr rfl fun _ _ => by ring

/-- All lengths in the stated real interval and arbitrary prime coefficients,
with a constant independent of all three inputs. -/
theorem theorem_10_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in atTop, ∀ N : ℝ, 1 ≤ N → N ≤ Q^(1.001:ℝ) →
      ∀ a : ℕ → ℂ,
        |(∑ q ∈ band Q, ∑ χ ∈ prim q, ‖∑ p ∈ primeSet ⌊N⌋₊, a p * χ p‖^2) -
          (∑ p ∈ primeSet ⌊N⌋₊, ‖a p‖^2 * ∑ q ∈ band Q with ¬p ∣ q, ((prim q).card:ℝ))| ≤
          C * Q^2 * Real.log (2+N/Q) / Real.log Q * (∑ p ∈ primeSet ⌊N⌋₊, ‖a p‖^2) := by
  refine ⟨alsCost,alsCost_pos,?_⟩
  filter_upwards [bilinear_als] with Q h N hN hV a
  have he := h N hN hV _ (Subset.refl _) a a
  rw [← energy_eq,diag_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    mul_assoc,Real.mul_self_sqrt (mass_nn _ _)] at he
  exact he


end Sieve

end
end EHWindow
