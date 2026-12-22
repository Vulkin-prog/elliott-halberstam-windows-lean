module

public import Windows.Reflection
public import ErdosGRH.Bridge.Defs
import ErdosGRH.Bridge.LogDeriv
import ErdosGRH.Bridge.Nonvanishing
import AffineGRH.New.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open MeasureTheory
open Complex (I)
open scoped ArithmeticFunction
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}

open ErdosGRH DirichletCharacter
variable [NeZero q]

theorem remove_pole (χ : DC q) (hs : s ≠ 1) (hn : χ.LFunction s ≠ 0) :
    ‖logDeriv χ.LFunction s‖ ≤ ‖logDeriv (entireL χ) s‖ + ‖s-1‖⁻¹ := by
  by_cases h : χ = 1
  · subst χ
    have e : logDeriv (entireL (1 : DC q)) s =
        logDeriv (1 : DC q).LFunction s + (s-1)⁻¹ := by
      rw [entireL,ite_eq_left rfl,logDeriv_apply,logDeriv_apply,
        deriv_LFunctionTrivChar₁_apply_of_ne_one q hs,LFunctionTrivChar₁,Function.update_of_ne hs]
      unfold LFunctionTrivChar
      field_simp [hn,sub_ne_zero.mpr hs]
    rw [e,← norm_inv] -- the triangle inequality at the completed value
    simpa [sub_neg_eq_add] using norm_le_norm_sub_add (logDeriv (1:DC q).LFunction s) (-(s-1)⁻¹)
  · rw [entireL,ite_eq_right h]
    exact le_add_of_nonneg_right (by positivity)

theorem right_log (hχ : χ.IsPrimitive) (hs : s.re = 1-edge L) :
    ‖logDeriv χ.LFunction s‖ ≤ 2304*Real.log (4*q*(|s.im|+5)) + (L+4) := by
  have he := edge_pos L
  have he' := edge_le L
  have h1 : s ≠ 1 := by intro e; rw [e,Complex.one_re] at hs; linarith
  have hne := off_line_nonzero hχ (s:=s) (by linarith)
    (fun h => h1 (mem_poles.mp h).2) (by linarith)
  refine (remove_pole χ h1 hne).trans (add_le_add ?_ ?_)
  · have hh := bridgeInput_entireL χ (fun z hz => entireL_ne_zero_of_GRH New.grh χ hz)
    have h := hh.norm_logDeriv_le (δ:=1/4) (σ:=s.re)
      (by norm_num) (by norm_num) (by linarith) (by linarith) s.im
    rw [Complex.re_add_im,show 144 / (1 / 4 : ℝ)^2 = 2304 by norm_num] at h
    exact h
  · rw [← inv_edge]
    apply inv_anti₀ he
    have h := Complex.abs_re_le_norm (s-1)
    rw [Complex.sub_re,Complex.one_re,hs,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_pos he] at h
    exact h

theorem left_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DC q}, χ.IsPrimitive →
      ∀ {L : ℕ}, 0 < L → (q:ℝ) ≤ X L → ∀ u : ℝ,
      ‖logDeriv χ.LFunction (line (edge L) u)‖ ≤ C*(L+|u|) := by
  obtain ⟨C,hC,hc⟩ := gamma_bound
  refine ⟨30000 + 4*C + 2*|Real.log π|,by positivity,?_⟩
  intro q hq χ hχ L hL hx u
  obtain ⟨s,hs,hi,h⟩ := reflection hC hc hχ (s := line (edge L) u)
    (by simp : edge L ≤ _) (by rw [line_re]; linarith [edge_le L])
  rw [line_re] at hs
  rw [line_im] at hi h
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_le_log hq' hx
  rw [log_X] at hlog
  apply h.trans
  apply (add_le_add (right_log hχ hs) le_rfl).trans
  rw [hi,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hq'.ne']
  unfold archBudget
  nlinarith [Real.log_le_self (show (0:ℝ) ≤ 4 by norm_num),
    Real.log_le_self (by positivity : 0 ≤ |u|+5),abs_nonneg u,abs_nonneg (Real.log π),
    mul_nonneg (abs_nonneg (Real.log π)) (abs_nonneg u)]

end
end EHWindow
