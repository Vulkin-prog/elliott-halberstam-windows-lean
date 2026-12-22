module

public import Windows.Heights
public import Windows.LeftIntegral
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

variable [NeZero q] {D : ℝ} {r : ℕ → ℝ}

theorem horizontal_zero (hb : Admissible b) (hL : 0 < L) (t : ℝ)
    (ht : Tendsto r atTop atTop) (hp : ∀ j, 0 < r j)
    (h : ∀ j, ∀ s : ℂ, |s.im| = r j → edge L ≤ s.re →
        s.re ≤ cLine → ‖logDeriv χ.LFunction s‖ ≤ D * (1+r j)^2)
    (y : ℕ → ℝ) (hy : ∀ j, |y j| = r j) :
    Tendsto (fun j => HIntegral (contour b L t χ) (edge L) cLine (y j)) atTop (𝓝 0) := by
  let K := Real.exp (L*2) * (6^L * Real.exp (T b) * Real.exp |t|)
  have ht' := (((weight_exp_limit 2).comp (ht.mono_right atTop_le_cocompact)).const_mul
    (K*D)).mul_const |cLine-edge L|
  rw [mul_zero,zero_mul] at ht'
  refine squeeze_zero_norm (fun j => ?_) ht'
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le (edge_lt L).le] at hx
  have ha : Safe (line x (y j)).re := by
    rw [line_re]
    unfold Safe
    exact ⟨by linarith [hx.1,edge_pos L],by unfold cLine at hx; linarith [hx.2]⟩
  have hi : |(line x (y j)).im| = r j := by rw [line_im,hy]
  have hl := h j _ hi (by rw [line_re]; exact hx.1.le) (by rw [line_re]; exact hx.2)
  change ‖contour b L t χ (line x (y j))‖ ≤ _
  rw [contour,norm_mul]
  apply (mul_le_mul (test_decay hb hL t ha) hl (norm_nonneg _) (by positivity)).trans_eq
  rw [hi,Function.comp_apply,abs_of_pos (hp j)]
  unfold K
  ring

theorem V_limit {g : ℂ → ℂ} (ht : Tendsto r atTop atTop)
    (hg : Integrable (fun u => g (line a u))) :
    Tendsto (fun j => VIntegral g a (-r j) (r j)) atTop
      (𝓝 (I*(∫ u : ℝ, g (line a u)))) := by
  exact (intervalIntegral_tendsto_integral hg (tendsto_neg_atTop_atBot.comp ht) ht).const_mul I

theorem rectangle_limit (hb : Admissible b) (hL : 0 < L) (t : ℝ) (hχ : χ.IsPrimitive)
    (hg : Integrable (fun u => contour b L t χ (line (edge L) u))) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ (∀ j, 0 < r j ∧ clearHeight χ (r j)) ∧
      Tendsto (fun j => RectangleIntegral' (contour b L t χ)
        (line (edge L) (-r j)) (line cLine (r j))) atTop
        (𝓝 (-primeTwist b L t χ - vertical (edge L) (contour b L t χ))) := by
  obtain ⟨D,_,r,ht,hr⟩ := full_heights hχ L
  refine ⟨r,ht,fun j => ⟨(hr j).1,(hr j).2.1⟩,?_⟩
  have hh := horizontal_zero hb hL t ht (fun j => (hr j).1) (fun j => (hr j).2.2)
  have hlo := hh (fun j => -r j) (fun j => by rw [abs_neg,abs_of_pos (hr j).1])
  have hup := hh r (fun j => abs_of_pos (hr j).1)
  have hv := ((((hlo.sub hup).add (V_limit ht (right_int hb hL t χ))).sub
    (V_limit ht hg)).const_mul (1/(twoπ*I)))
  simp only [RectangleIntegral',RectangleIntegral,line_re,line_im,smul_eq_mul]
  rw [← right_integral hb hL t χ]
  have e (x y : ℂ) : (1/(twoπ*I)) * (0-0+I*x-I*y) = x/twoπ-y/twoπ := by
    field_simp [twoπ_ne,Complex.I_ne_zero]
    ring
  rw [e] at hv
  exact hv

end
end EHWindow
