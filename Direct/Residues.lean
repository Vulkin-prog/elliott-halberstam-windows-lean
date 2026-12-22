module

public import Direct.Rectangle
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


/-! # Residues on both sides of the imaginary axis -/

theorem residues (hb : Admissible b) (L : ℕ) (t : ℝ) (hχ : χ.IsPrimitive)
    (hR : 0 < R) (hr : Clear χ R) :
    RectangleIntegral' (contour b L t χ) (line left (-R)) (line cLine R) =
      residueSum b L t χ (roots hχ R) - (if q = 1 then pole b L t else 0) := by
  have hre : (line left (-R)).re ≤ (line cLine R).re := by
    simpa only [line_re] using left_lt.le
  have him : (line left (-R)).im ≤ (line cLine R).im := by
    simpa only [line_im] using neg_le_self hR.le
  have hd : Disjoint (roots hχ R) (poles q) := by
    refine disjoint_left.mpr fun s hs hp => ?_
    rcases (mem_roots hχ).mp hs with ⟨rfl,_⟩|hs'
    · exact zero_ne_one (mem_poles.mp hp).2
    have he := ((mem_boxZero hχ).mp hs').1.2.2
    rw [(mem_poles.mp hp).2,Complex.one_re] at he
    exact lt_irrefl _ he
  have h := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv_of_poles
    (f := χ.LFunction) hre him _ _ hd
    (fun p hp => by rw [(mem_poles.mp hp).2]; exact box_one hR)
    (fun _ hs => L_analytic χ (regular hχ hs.2))
    (test_analytic_box hb L t hR) (clearBorder hχ hR hr)
    (fun _ hs => zeros_in_box hχ hR hr hs.1 hs.2) (inside hχ hR.le) (fun _ => 1)
    (pole_limit χ)
  have he : (∑ p ∈ poles q, ((1:ℕ):ℂ)*test b L t p) = (if q=1 then pole b L t else 0) := by
    by_cases hq : q = 1 <;> simp [poles,hq,test_one]
  rw [he] at h
  simp only [residueSum,mult,dirL_eq]
  exact h

theorem zero_term (hb : Admissible b) (L : ℕ) (t : ℝ) :
    ‖test b L t 0‖ ≤ X L^b := by
  have hr : ((0:ℂ)-t*I).re = 0 := by simp
  rw [norm_test,Complex.zero_re,mul_zero,Real.exp_zero,one_mul]
  exact (F_core hb L hr.ge (by linarith)).trans_eq (by rw [hr,sub_zero,mul_one])

theorem origin_cost (hb : Admissible b) (L : ℕ) (t : ℝ) (hχ : χ.IsPrimitive) (R : ℝ) :
    ‖residueSum b L t χ (roots hχ R) - residueSum b L t χ (boxZero hχ R)‖ ≤ X L^b := by
  unfold roots
  split_ifs with h
  · have hh : (0:ℂ) ∉ boxZero hχ R := by
      intro he
      have := ((mem_boxZero hχ).mp he).1.2.1
      simp at this
    rw [residueSum,residueSum,sum_insert hh,add_sub_cancel_right,
      origin_simple hχ h,Nat.cast_one,one_mul]
    exact zero_term hb L t
  · rw [sub_self,norm_zero]
    exact Real.rpow_nonneg (X_pos _).le _


end
end EHWindow.Direct
