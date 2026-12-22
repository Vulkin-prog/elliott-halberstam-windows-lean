module

public import Direct.FixedEdge
public import Direct.LogEdge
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


/-! # Integral on the left side of the rectangle -/

theorem left_integral (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ,
      Integrable (fun u => contour b L t χ (line left u)) ∧
        ‖vertical left (contour b L t χ)‖ ≤ C*X L^b*(L+|t|) := by
  obtain ⟨C,hC,h⟩ := left_log
  let f := fun u : ℝ => (1+|u|)^(1:ℕ) * Real.exp (-|u|)
  let D := Real.exp (T b) * C
  have hd : 0 < D := by unfold D; positivity
  have hf : Integrable f := weight_exp_integrable 1
  refine ⟨D*(|(∫ u, f u)|+1)/(2*π), by positivity, ?_⟩
  intro L hL q _ hq χ hχ t
  let K := D*X L^b*(L+|t|)
  have hp := X_pos L
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound : ∀ᵐ u : ℝ, ‖contour b L t χ (line left u)‖ ≤ K * f (u-t) := by
    refine Eventually.of_forall fun u => ?_
    have ht : (L:ℝ)+|u| ≤ (L+|t|)*(1+|u-t|) := by
      have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
      nlinarith [abs_sub_abs_le_abs_sub u t,abs_nonneg t,abs_nonneg (u-t)]
    rw [contour,norm_mul]
    apply (mul_le_mul (test_left hb hL t u) ((h hχ hL hq u).trans
      (mul_le_mul_of_nonneg_left ht hC.le)) (norm_nonneg _) (by positivity)).trans_eq
    unfold K f D
    ring
  have hg := (hf.comp_sub_right t).const_mul K
  constructor
  · exact hg.mono' (contour_cts hb L t left_safe (by norm_num [left])
      (left_nonzero hχ)).aestronglyMeasurable hbound
  · have hg' := norm_integral_le_of_norm_le hg hbound
    rw [integral_const_mul,integral_sub_right_eq_self] at hg'
    rw [vertical,norm_div,twoπ_norm]
    calc
      _ ≤ K*(|(∫ u, f u)|+1)/(2*π) := by
        exact div_le_div_of_nonneg_right (hg'.trans
          (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫ u, f u)]) hK)) (by positivity)
      _ = _ := by unfold K; ring

end
end EHWindow.Direct
