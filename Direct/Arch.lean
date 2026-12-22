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


/-! # The gamma factor to the left of zero

A two-unit shift keeps all gamma functions on the positive side.
The elementary logarithmic correction is small both at −1/25 and
on the selected horizontal sides. -/

theorem arch_shift (q κ : ℕ) [NeZero q] (hl : left ≤ s.re) (h0 : s ≠ 0) :
    DifferentiableAt ℂ (archChi q κ) s ∧
    logDeriv (archChi q κ) s = logDeriv (archChi q κ) (s+2) - 1/(s+κ) := by
  have hn := (not_exceptional κ hl h0).1
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hπ : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : 0 < (s+2).re := by simp; unfold left at hl; linarith
  let k := (2*(π:ℂ))/(q:ℂ)
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hπ) hq
  let f : ℂ → ℂ := fun z => z + 2
  let g : ℂ → ℂ := fun z => z + κ
  have H : archChi q κ =ᶠ[𝓝 s] fun z => k * ((archChi q κ ∘ f) z / g z) := by
    have hg : ContinuousAt g s := (continuousAt_id.add_const _)
    filter_upwards [hg.eventually_ne hn] with z hz
    change z + (κ:ℂ) ≠ 0 at hz
    simp only [archChi,Function.comp_apply,f,g,k]
    rw [add_right_comm z 2, Complex.Gammaℝ_add_two hz,show (z+2)/2 = z/2+1 by ring,
      Complex.cpow_add _ _ hq,Complex.cpow_one]
    field_simp
  have hd : DifferentiableAt ℂ (archChi q κ) (f s) :=
    (archChi_differentiableOn q κ _ hp).differentiableAt (RvM.isOpen_rightHalfPlane.mem_nhds hp)
  have hf : HasDerivAt f 1 s := (hasDerivAt_id s).add_const _
  have hg : HasDerivAt g 1 s := (hasDerivAt_id s).add_const _
  have hc := hd.comp s hf.differentiableAt
  refine ⟨H.differentiableAt_iff.mpr ((hc.div hg.differentiableAt hn).const_mul _),?_⟩
  have ha : (archChi q κ ∘ f) s ≠ 0 := archChi_ne_zero q κ hp
  rw [(logDeriv_congr_nhds H).eq_of_nhds,logDeriv_const_mul _ k hk,
    logDeriv_fun_div s ha (show g s ≠ 0 from hn) hc hg.differentiableAt,
    logDeriv_comp hd hf.differentiableAt,hf.deriv,mul_one,logDeriv_apply g,hg.deriv]

theorem split_sym (χ : DC q) (hl : left ≤ s.re) (h0 : s ≠ 0)
    (h1 : s ≠ 1) (hz : χ.LFunction s ≠ 0) :
    logDeriv (completedLSym χ) s - logDeriv χ.LFunction s =
      logDeriv (archChi q (parity χ)) s := by
  have hg := (not_exceptional (parity χ) hl h0).2
  have hf : completedLSym χ =ᶠ[𝓝 s] fun w => archChi q (parity χ) w * χ.LFunction w := by
    have hh := Complex.differentiable_Gammaℝ_inv.comp
      (differentiable_id.add_const (parity χ:ℂ))
    have ha : ContinuousAt (fun z : ℂ => (Complex.Gammaℝ (z+parity χ))⁻¹) s :=
      hh.continuous.continuousAt
    filter_upwards [eventually_ne_nhds h0,ha.eventually_ne (inv_ne_zero hg)] with w hw hn
    have hw' : Complex.Gammaℝ (w+parity χ) ≠ 0 := by simpa using hn
    rw [LFunction_eq_completed_div_gammaFactor χ w (.inl hw),gammaFactor_eq_parity]
    simp only [completedLSym,archChi]
    field_simp
  have ha : archChi q (parity χ) s ≠ 0 := mul_ne_zero (qpow_ne_zero _) hg
  rw [(logDeriv_congr_nhds hf).eq_of_nhds,logDeriv_fun_mul s ha hz (arch_shift q _ hl h0).1
    (L_analytic χ (.inl h1)).differentiableAt, add_sub_cancel_right]


end
end EHWindow.Direct
