module

public import Windows.Weight
public import Windows.Moments
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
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

/-! # The test function on a rectangle avoiding the trivial zeros

Move the integration line only as far as 1/(L+4). With this choice the
factor X^s costs at most e on the left side. -/

def edge (L : ℕ) : ℝ := ((L:ℝ)+4)⁻¹
def cLine : ℝ := 1+1/100
def test (b : ℝ) (L : ℕ) (t : ℝ) (s : ℂ) :=
  Complex.exp ((L:ℂ)*s) * F b L (s-t*I)

def primeTerm (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  (Λ n : ℂ) * Wt b L t (n/X L)

def primeTwist (b : ℝ) (L : ℕ) (t : ℝ) (χ : DC q) :=
  ∑' n : ℕ, χ n * primeTerm b L t n

def pole (b : ℝ) (L : ℕ) (t : ℝ) := (X L:ℂ) * F b L (1-t*I)

theorem test_one (b : ℝ) (L : ℕ) (t : ℝ) : test b L t 1 = pole b L t := by
  simp [test,pole,X]

theorem test_kernel (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) :
    test b L t ρ = root L * kernel b L t ρ := by
  have hx : root L = Real.exp ((L:ℝ)/2) := by
    rw [root,Real.sqrt_eq_rpow,exp_scale]
    congr 1
    ring
  rw [test,kernel,hx,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (X_pos L).ne'),
    ← Complex.ofReal_log (X_pos _).le,log_X,Complex.ofReal_exp,← mul_assoc,← Complex.exp_add]
  push_cast
  ring_nf

theorem norm_test (b : ℝ) (L : ℕ) (t : ℝ) (s : ℂ) :
    ‖test b L t s‖ = Real.exp (L * s.re) * ‖F b L (s-t*I)‖ := by
  rw [test,norm_mul,Complex.norm_exp]
  simp

theorem edge_pos (L : ℕ) : 0 < edge L := by unfold edge; positivity
theorem edge_le (L : ℕ) : edge L ≤ 1/4 :=
  (inv_le_inv₀ (by positivity : 0 < (L:ℝ)+4) (by norm_num : (0:ℝ)<4)).mpr
    (by linarith [Nat.cast_nonneg (α := ℝ) L]) |>.trans_eq (by norm_num)
theorem edge_mul_le (L : ℕ) : (L:ℝ) * edge L ≤ 1 := by
  rw [edge,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith
theorem inv_edge (L : ℕ) : (edge L)⁻¹ = (L:ℝ)+4 := inv_inv _
theorem cLine_gt : 1 < cLine := by unfold cLine; norm_num
theorem cLine_le : cLine ≤ 3/2 := by unfold cLine; norm_num
theorem edge_safe (L : ℕ) : Safe (edge L) := safe_core (edge_pos L).le (by linarith [edge_le L])

theorem F_continuous (hb : Admissible b) (L : ℕ) (ha : Safe a) :
    Continuous (fun u => F b L (line a u)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  exact (d_F hb L (s := line a u) (by simpa)).continuousAt.comp (continuous_line a).continuousAt

theorem F_int (hb : Admissible b) (hL : 0 < L) (ha : Safe a) :
    Integrable (fun u => F b L (line a u)) := by
  refine (exp_abs_integrable.const_mul (6^L * Real.exp (T b))).mono'
    (F_continuous hb L ha).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  simpa using F_decay hb hL (s := line a u) (by simpa)

theorem test_d (hb : Admissible b) (L : ℕ) (t : ℝ) (hs : Safe s.re) :
    DifferentiableAt ℂ (test b L t) s := by
  have hf := d_F hb L (s := s-t*I) (by simpa)
  unfold test
  exact DifferentiableAt.mul (by fun_prop)
    (hf.comp (g := F b L) (f := fun w : ℂ => w-t*I) s (show DifferentiableAt ℂ (fun w : ℂ => w-t*I) s by fun_prop))

theorem test_cts (hb : Admissible b) (L : ℕ) (t : ℝ) (ha : Safe a) :
    Continuous (fun u => test b L t (line a u)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  exact (test_d hb L t (s := line a u) (by simpa)).continuousAt.comp (continuous_line a).continuousAt

theorem line_shift_im (a u t : ℝ) : line a u - t*I = line a (u-t) := by
  unfold line
  push_cast
  ring

theorem test_int (hb : Admissible b) (hL : 0 < L) (t : ℝ) (ha : Safe a) :
    Integrable (fun u => test b L t (line a u)) := by
  rw [← integrable_norm_iff (test_cts hb L t ha).aestronglyMeasurable]
  simp only [norm_test,line_re,line_shift_im]
  exact ((F_int hb hL ha).norm.comp_sub_right t).const_mul _

theorem test_decay (hb : Admissible b) (hL : 0 < L) (t : ℝ) (hs : Safe s.re) :
    ‖test b L t s‖ ≤
      (Real.exp (L*2) * (6^L * Real.exp (T b) * Real.exp |t|)) * Real.exp (-|s.im|) := by
  have he := F_decay hb hL (s := s-t*I) (by simpa)
  rw [norm_test]
  rw [show (s-(t:ℂ)*I).im = s.im-t by simp] at he
  rw [mul_assoc (Real.exp _),mul_assoc (6^L*_)]
  refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith [hs.2] : s.re ≤ 2) (Nat.cast_nonneg _)))
    (he.trans ?_) (norm_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [abs_sub_abs_le_abs_sub s.im t])) (by positivity)

@[simp] theorem primeTerm_zero (b : ℝ) (L : ℕ) (t : ℝ) : primeTerm b L t 0 = 0 := by
  simp [primeTerm]

theorem primeTerm_norm (b : ℝ) (L : ℕ) (t : ℝ) (n : ℕ) :
    ‖primeTerm b L t n‖ = Λ n * ‖W b L (n/X L)‖ := by
  rw [primeTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,norm_Wt]

end
end EHWindow
