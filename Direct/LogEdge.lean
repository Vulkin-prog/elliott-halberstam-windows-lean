module

public import Direct.ArchBound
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


/-! # A conductor-uniform bound from absolute convergence

Reflect the fixed left edge of the rectangle to real part 26/25.
The von Mangoldt Dirichlet series there is a common majorant. -/

theorem right_log :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DC q) (s : ℂ), s.re = 1-left →
      ‖logDeriv χ.LFunction s‖ ≤ C := by
  let f := fun n => (Λ n : ℂ)
  let a := 1-left
  have ha : 1 < a := by norm_num [a,left]
  have hs : LSeriesSummable f (a:ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa only [Complex.ofReal_re])
  have hn := hs.norm
  refine ⟨∑' n, ‖LSeries.term f (a:ℂ) n‖,tsum_nonneg (fun _ => norm_nonneg _),?_⟩
  intro q _ χ s he
  rw [← norm_neg,← neg_L_series χ (by rw [he]; exact ha)]
  have hu (n : ℕ) : ‖LSeries.term (twistedCoeff χ) s n‖ ≤ ‖LSeries.term f (a:ℂ) n‖ := by
    refine (LSeries.norm_term_le (g:=f) s ?_).trans_eq ?_
    · rw [twistedCoeff,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    · rw [LSeries.norm_term_eq,LSeries.norm_term_eq,he,Complex.ofReal_re]
  have ht := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu hn
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hu hn)

theorem left_nonzero (hχ : χ.IsPrimitive) (u : ℝ) : χ.LFunction (line left u) ≠ 0 := by
  exact outside hχ (by simp) (by rw [line_re]; norm_num [left])
    (ne_of_apply_ne Complex.re (by simp [left]))

theorem left_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {χ : DC q}, χ.IsPrimitive →
      ∀ {L : ℕ}, 0 < L → (q:ℝ) ≤ X L → ∀ u : ℝ,
      ‖logDeriv χ.LFunction (line left u)‖ ≤ C*(L+|u|) := by
  obtain ⟨C,hC,hc⟩ := gamma_bound
  obtain ⟨D,hD,hd⟩ := right_log
  refine ⟨100 + 4*C + 2*|Real.log π| + D,by positivity,?_⟩
  intro q _ χ hχ L hL hx u
  have hr : 1 < 1-left := by norm_num [left]
  obtain ⟨_,s,hs,hi,h⟩ := sides hC hc hχ (s:=line left u) (by simp)
    (by rw [line_re]; norm_num [left]) (.inl (line_re _ _)) (by
      intro z hz _
      rw [line_re] at hz
      have hn : z ≠ 1 := by intro e; rw [e,Complex.one_re] at hz; linarith
      exact χ.LFunction_ne_zero_of_one_le_re (.inr hn) (by linarith))
  rw [line_re] at hs
  rw [line_im] at h
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_le_log hq hx
  rw [log_X] at hlog
  apply h.trans
  apply (add_le_add (hd χ _ hs) le_rfl).trans
  unfold archBudget
  push_cast
  nlinarith [abs_nonneg u,abs_nonneg (Real.log π),mul_nonneg (abs_nonneg (Real.log π)) (abs_nonneg u),
    mul_nonneg hD (abs_nonneg u),mul_nonneg hC.le (abs_nonneg u)]


end
end EHWindow.Direct
