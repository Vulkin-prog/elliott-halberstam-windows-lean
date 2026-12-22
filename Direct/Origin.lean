module

public import Direct.Symmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
open Zeta23 ThmE DirichletCharacter
variable {b t a u R C : ℝ} {q n L : ℕ} {χ : DC q} {s z : ℂ}
variable [NeZero q]


/-! # The possible trivial zero at the origin

At conductor one the value is −1/2. For every other primitive character,
the completed function is nonzero at zero and the inverse gamma factor
has a simple zero there precisely in the even case. -/

theorem origin_simple (hχ : χ.IsPrimitive) (h0 : χ.LFunction 0 = 0) : mult χ 0 = 1 := by
  by_cases hq : q = 1
  · subst q
    rw [LFunction_modOne_eq,riemannZeta_zero] at h0
    norm_num at h0
  have hn := lt_of_le_of_ne NeZero.one_le (Ne.symm hq)
  have hc : completedLFunction χ 0 ≠ 0 := by
    intro he
    have hh := ((completedLFunction_eq_zero_iff hn hχ).mp he).2.1
    simp at hh
  have heven : χ.Even := by
    rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr hq),div_eq_zero_iff] at h0
    rcases χ.even_or_odd with h|h
    · exact h
    · have h' := h0.resolve_left hc
      rw [h.gammaFactor_def,zero_add,Complex.Gammaℝ_one] at h'
      exact False.elim (one_ne_zero h')
  let g : ℂ → ℂ := fun z => completedLFunction χ z * (Complex.Gammaℝ (z+2))⁻¹ / (2*π)
  have hg : AnalyticAt ℂ g 0 := by
    have h₁ := differentiable_completedLFunction (ne_one_of_primitive hn hχ)
    have h₂ : Differentiable ℂ (fun z : ℂ => (Complex.Gammaℝ (z+2))⁻¹) :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
    exact ((h₁.mul h₂).div_const _).analyticAt _
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : Complex.Gammaℝ (0+2) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  have hnz : g 0 ≠ 0 := div_ne_zero (mul_ne_zero hc (inv_ne_zero h2))
    (mul_ne_zero (by norm_num) hπ)
  have hm : analyticOrderAt χ.LFunction 0 = ↑(1:ℕ) := by
    apply (L_analytic χ (.inr (ne_one_of_primitive hn hχ))).analyticOrderAt_eq_natCast.mpr
    refine ⟨g,hg,hnz,?_⟩
    filter_upwards with z
    by_cases hz : z = 0
    · simp [hz,h0]
    rw [LFunction_eq_completed_div_gammaFactor χ z (.inr hq),heven.gammaFactor_def,
      sub_zero,pow_one,smul_eq_mul]
    unfold g
    rw [Complex.Gammaℝ_add_two hz]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp
  rw [mult,dirL_eq,hm]
  simp


end
end EHWindow.Direct
