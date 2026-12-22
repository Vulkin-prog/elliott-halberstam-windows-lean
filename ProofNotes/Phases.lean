module

public import Windows.Rotated
public import Windows.Tuples
public import Windows.CriticalFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
open Mix
variable {q r : ℕ}

/-! The coefficients in §§1 and 2 have balanced holomorphic and
antiholomorphic factors. One can rotate all of them at the same height. -/

theorem opposite_conductor {ι : Type*} [Fintype ι] (u : ι → ℤ) (x : ι → DC q) :
    (charProduct (-u) x).conductor = (charProduct u x).conductor := by
  have he : charProduct (-u) x = (charProduct u x)⁻¹ := by
    change (∏ i, x i ^ (-u) i) = (∏ i, x i ^ u i)⁻¹
    simp [zpow_neg,prod_inv_distrib]
  rw [he,DirichletCharacter.conductor_inv]

private theorem balanced (z X Y : ℂ) (hz : ‖z‖ = 1) :
    z * X * conj (z * Y) = X * conj Y := by
  have hu : z * conj z = 1 := by rw [Complex.mul_conj',hz]; simp
  rw [map_mul,show z*X*(conj z*conj Y)=(z*conj z)*(X*conj Y) by ring,hu,one_mul]

/-- The factor left in (1.4) after cancelling the height phase. -/
def residual (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) :=
  (R b L:ℂ)^(I*ρ.im) * (↑((1+h b)/(1+h b*Real.cosh (π*(ρ.im-t)))):ℂ)^L

theorem cancelled_pair (b : ℝ) (L : ℕ) (t : ℝ) {ρ κ : ℂ}
    (hρ : ρ.re = 1/2) (hκ : κ.re = 1/2) :
    kernel b L t ρ * conj (kernel b L t κ) =
      residual b L t ρ * conj (residual b L t κ) := by
  rw [kernel_on_line b L t hρ,kernel_on_line b L t hκ,mul_assoc (Complex.exp _) ((R b L:ℂ)^(I*ρ.im)),
    mul_assoc (Complex.exp _) ((R b L:ℂ)^(I*κ.im))]
  apply balanced
  simp [Complex.norm_exp]

/-- The rotated sums of Theorem 2.2 give the same product for each tuple. -/
theorem cancelled_tuple (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) (x : Slots r → DC q) :
    (∏ i : Fin r, conj (x (.inl i) a.val) * rotated b L t q (x (.inl i))) *
      conj (∏ i : Fin r, conj (x (.inr i) a.val) * rotated b L t q (x (.inr i))) =
        tupleWeight b L t a x := by
  have he (i : Slots r) :
      conj (x i a.val) * rotated b L t q (x i) = rotation b L t * phased b L t a (x i) := by
    rw [rotated,phased,mul_left_comm]
  unfold tupleWeight
  rw [Fintype.prod_sum_type]
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,entry,Sum.elim_inl,
    Sum.elim_inr]
  rw [balanced (rotation b L t ^ r) _ _ (by rw [norm_pow,Mix.rotation,cis_norm,one_pow]),map_prod]

end
end EHWindow.Short
