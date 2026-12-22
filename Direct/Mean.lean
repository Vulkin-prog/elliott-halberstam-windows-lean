module

public import Direct.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # The diagonal as an average over reduced classes

This step controls the low range by the complete moment. No individual
estimate of a sum over zeros is used.
-/

theorem unit_inner [NeZero q] (χ ψ : DC q) :
    ∑ a : UnitClass q, conj (χ a.val) * ψ a.val =
      if χ = ψ then (Fintype.card (UnitClass q) : ℂ) else 0 := by
  have he (a : UnitClass q) : conj (χ a.val) * χ a.val = 1 := by
    rw [mul_comm,Complex.mul_conj',χ.unit_norm_eq_one a,Complex.ofReal_one,one_pow]
  by_cases h : χ = ψ
  · subst ψ
    simp [he]
  rw [ite_eq_right h]
  obtain ⟨u,hu⟩ := not_forall.mp (mt MulChar.ext h)
  have hc : conj (χ u.val) * ψ u.val ≠ 1 := by
    intro hx
    apply hu
    apply mul_left_cancel₀ (show conj (χ u.val) ≠ 0 from
      left_ne_zero_of_mul (by rw [he]; exact one_ne_zero : conj (χ u.val)*χ u.val ≠ 0))
    rw [he,hx]
  apply eq_zero_of_mul_eq_self_left hc
  rw [mul_sum]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective u) _ (fun a : UnitClass q =>
    conj (χ a.val) * ψ a.val) (fun a => by rw [Units.val_mul,map_mul,map_mul,map_mul];ring)

theorem primitive_parseval [NeZero q] (b : ℝ) (L : ℕ) (t : ℝ) :
    ∑ a : UnitClass q, ‖P b L t a‖^2 =
      (Fintype.card (UnitClass q):ℝ) * V2 b L t q := by
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.mul_conj',Complex.ofReal_pow]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,V2,Complex.ofReal_mul,Complex.ofReal_natCast,he,P,
    phased,map_sum,map_mul,Complex.conj_conj,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun χ hχ => ?_
  rw [sum_comm]
  have h (ψ : DC q) :
      ∑ a : UnitClass q, conj (χ a.val)*Z b L t χ*(ψ a.val*conj (Z b L t ψ)) =
        Z b L t χ*conj (Z b L t ψ)*(if χ=ψ then (Fintype.card (UnitClass q):ℂ) else 0) := by
    rw [← unit_inner χ ψ,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [h,mul_ite,mul_zero,sum_ite_eq,hχ,ite_true]
  ring

theorem V2_le_max [NeZero q] (b : ℝ) (L : ℕ) (t : ℝ) :
    V2 b L t q ≤ Pmax b L t q ^ 2 := by
  have hp : (0:ℝ) < Fintype.card (UnitClass q) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← primitive_parseval]
  refine (sum_le_sum (fun a _ => pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_maxNorm (P (q:=q) b L t) a) 2)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Pmax]

end
end EHWindow.Direct
