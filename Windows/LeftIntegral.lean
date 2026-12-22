module

public import Windows.LeftLog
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

theorem F_core (hb : Admissible b) (L : ℕ) (hl : 0 ≤ s.re) (hu : s.re ≤ 1) :
    ‖F b L s‖ ≤ X L ^ (b*(1-s.re)) := by
  rw [F_base,norm_pow,norm_base,exp_scale,mul_comm (b*_ : ℝ),Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) (div_le_self (Real.exp_pos _).le (den_core hb hl hu)) _

theorem Xb_one (hb : Admissible b) (L : ℕ) : 1 ≤ X L ^ b := by
  rw [exp_scale]
  exact Real.one_le_exp_iff.mpr (mul_nonneg hb.1.le (Nat.cast_nonneg _))

theorem test_left (hb : Admissible b) (hL : 0 < L) (t u : ℝ) :
    ‖test b L t (line (edge L) u)‖ ≤
      Real.exp 1 * (X L ^ b * Real.exp (T b) * Real.exp (-|u-t|)) := by
  rw [norm_test,line_re,line_shift_im]
  refine mul_le_mul (Real.exp_le_exp.mpr (edge_mul_le L)) ?_ (norm_nonneg _) (Real.exp_pos _).le
  rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
  rcases le_total (T b) |u-t| with h|h
  · have ha : Safe (line (edge L) (u-t)).re := by rw [line_re]; exact edge_safe L
    exact (F_tail_wide hb hL ha (by simpa)).trans (by
      rw [line_im]
      exact le_mul_of_one_le_left (Real.exp_pos _).le (Xb_one hb L))
  · have he := edge_pos L
    apply (F_core hb L (s := line (edge L) (u-t)) (by simpa using he.le) (by rw [line_re]; linarith [edge_le L])).trans
    apply le_trans _ (le_mul_of_one_le_right (Real.rpow_nonneg (X_pos _).le _)
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr h)))
    rw [line_re,exp_scale,exp_scale]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by nlinarith [hb.1]) (Nat.cast_nonneg _))

theorem left_integral (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ {χ : DC q}, χ.IsPrimitive → ∀ t : ℝ,
      Integrable (fun u => contour b L t χ (line (edge L) u)) ∧
        ‖vertical (edge L) (contour b L t χ)‖ ≤ C*X L^b*(L+|t|) := by
  obtain ⟨C,hC,h⟩ := left_log
  let f := fun u : ℝ => (1+|u|)^(1:ℕ) * Real.exp (-|u|)
  let D := Real.exp 1 * Real.exp (T b) * C
  have hd : 0 < D := by unfold D; positivity
  have hf : Integrable f := weight_exp_integrable 1
  refine ⟨D*(|(∫ u, f u)|+1)/(2*π), by positivity, ?_⟩
  intro L hL q _ hq χ hχ t
  let K := D*X L^b*(L+|t|)
  have hp := X_pos L
  have hK : 0 ≤ K := by unfold K; positivity
  have hbound : ∀ᵐ u : ℝ, ‖contour b L t χ (line (edge L) u)‖ ≤ K * f (u-t) := by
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
  · refine hg.mono' (contour_cts hb L t (edge_safe L)
      (by linarith [edge_le L]) ?_).aestronglyMeasurable hbound
    intro u
    apply off_line_nonzero hχ (by rw [line_re]; exact edge_pos _)
    · intro he
      have hm := congrArg Complex.re (mem_poles.mp he).2
      rw [line_re,Complex.one_re] at hm
      linarith [edge_le L]
    · rw [line_re]
      linarith [edge_le L]
  · have hg' := norm_integral_le_of_norm_le hg hbound
    rw [integral_const_mul,integral_sub_right_eq_self] at hg'
    rw [vertical,norm_div,twoπ_norm]
    calc
      _ ≤ K*(|(∫ u, f u)|+1)/(2*π) := by
        exact div_le_div_of_nonneg_right (hg'.trans
          (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (∫ u, f u)]) hK)) (by positivity)
      _ = _ := by unfold K; ring

end
end EHWindow
