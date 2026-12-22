module

public import Windows.MellinTest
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

/-! # The right-hand vertical line as an absolutely convergent prime sum -/

variable {f : ℕ → ℂ}

theorem term_mellin (b : ℝ) (L : ℕ) (t a u : ℝ) (f : ℕ → ℂ) (hn : 0 < n) :
    test b L t (line a u) * LSeries.term f (line a u) n =
    (f n * Complex.exp (-(t*I)*Real.log (n/X L))) *
      (F b L (line a (u-t)) * Complex.exp (-(line a (u-t))*Real.log (n/X L))) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : Complex.exp ((L:ℂ)*line a u) / (n:ℂ) ^ line a u =
      Complex.exp (-(t*I)*Real.log (n/X L)) *
        Complex.exp (-(line a (u-t))*Real.log (n/X L)) := by
    rw [← Complex.ofReal_natCast n,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn'.ne'),
      ← Complex.ofReal_log hn'.le,← Complex.exp_sub,← Complex.exp_add,Real.log_div hn'.ne'
        (X_pos L).ne',log_X,← line_shift_im]
    push_cast
    congr 1
    ring
  rw [test,line_shift_im,LSeries.term_of_ne_zero hn.ne']
  calc
    _ = (Complex.exp ((L:ℂ)*line a u) / (n:ℂ)^line a u) * f n *
        F b L (line a (u-t)) := by ring
    _ = _ := by rw [he]; ring

theorem term_vertical (hb : Admissible b) (hL : 0 < L) (ha : Safe a)
    (t : ℝ) (hf : f 0 = 0) (n : ℕ) :
    (∫ u, test b L t (line a u) * LSeries.term f (line a u) n) / twoπ =
      f n * Wt b L t (n/X L) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [hf]
  · simp_rw [term_mellin b L t a _ f hn]
    rw [integral_const_mul,integral_sub_right_eq_self
      (fun u => F b L (line a u) * Complex.exp (-(line a u)*Real.log (n/X L))) t,
      Wt,W,logWeight_line hb hL ha]
    ring

theorem term_cts (f : ℕ → ℂ) (a : ℝ) (n : ℕ) :
    Continuous (fun u => LSeries.term f (line a u) n) := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp; exact continuous_const
  simp_rw [LSeries.term_of_ne_zero hn]
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  exact continuous_const.div ((continuous_line a).const_cpow (Or.inl hn'))
    (fun _ => by rw [Complex.cpow_def_of_ne_zero hn']; exact Complex.exp_ne_zero _)

theorem term_norm (f : ℕ → ℂ) (a u : ℝ) (n : ℕ) :
    ‖LSeries.term f (line a u) n‖ = ‖LSeries.term f a n‖ := by
  simp only [LSeries.norm_term_eq,line_re,Complex.ofReal_re]

theorem sum_vertical (hb : Admissible b) (hL : 0 < L) (ha : Safe a) (t : ℝ)
    (hf : f 0 = 0) (hs : LSeriesSummable f a) :
    HasSum (fun n : ℕ => f n * Wt b L t (n/X L))
      (vertical a (fun s => test b L t s * LSeries f s)) := by
  let G := fun n u => test b L t (line a u) * LSeries.term f (line a u) n
  have hn (n : ℕ) (u : ℝ) : ‖G n u‖ = ‖test b L t (line a u)‖ * ‖LSeries.term f a n‖ := by
    rw [show G n u = _ from rfl,norm_mul,term_norm]
  have hi := test_int hb hL t ha
  have hg (n : ℕ) : Integrable (G n) := by
    have hc : Continuous (G n) := (test_cts hb L t ha).mul (term_cts f a n)
    rw [← integrable_norm_iff hc.aestronglyMeasurable]
    simp_rw [hn]
    exact hi.norm.mul_const _
  have hs' : Summable (fun n => ∫ u, ‖G n u‖) := by
    simp_rw [hn,integral_mul_const]
    exact (show Summable (LSeries.term f a) from hs).norm.mul_left _
  have h := (hasSum_integral_of_summable_integral_norm hg hs').div_const twoπ
  unfold G at h
  simp_rw [term_vertical hb hL ha t hf,tsum_mul_left] at h
  exact h

theorem prime_summable (hb : Admissible b) (hL : 0 < L) (t : ℝ) :
    Summable (primeTerm b L t) :=
  (sum_vertical hb hL safe_c t (f := fun n => (Λ n : ℂ)) (by simp)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp))).summable

theorem char_summable (hb : Admissible b) (hL : 0 < L) (t : ℝ) (χ : DC q) :
    Summable (fun n : ℕ => χ n * primeTerm b L t n) := by
  refine (prime_summable hb hL t).norm.of_norm_bounded fun n => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

def twistedCoeff (χ : DC q) (n : ℕ) := χ n * (Λ n : ℂ)

theorem neg_L_series [NeZero q] (χ : DC q) (hs : 1 < s.re) :
    LSeries (twistedCoeff χ) s = -logDeriv χ.LFunction s := by
  rw [logDeriv_apply,← neg_div,χ.deriv_LFunction_eq_deriv_LSeries hs,
    χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

def contour (b : ℝ) (L : ℕ) (t : ℝ) [NeZero q] (χ : DC q) (s : ℂ) :=
  test b L t s * logDeriv χ.LFunction s

theorem right_integral (hb : Admissible b) (hL : 0 < L) (t : ℝ) [NeZero q] (χ : DC q) :
    vertical cLine (contour b L t χ) = -primeTwist b L t χ := by
  have hs := sum_vertical hb hL safe_c t (f := twistedCoeff χ) (by simp [twistedCoeff])
    (χ.LSeriesSummable_twist_vonMangoldt (by simp))
  have he : (fun n => twistedCoeff χ n * Wt b L t (n/X L)) =
      (fun n : ℕ => χ n * primeTerm b L t n) := by ext1; rw [twistedCoeff,mul_assoc,primeTerm]
  rw [he] at hs
  rw [primeTwist,hs.tsum_eq,vertical,vertical]
  have hu (u : ℝ) : LSeries (twistedCoeff χ) (line cLine u) =
      -logDeriv χ.LFunction (line cLine u) := neg_L_series χ (by rw [line_re]; exact cLine_gt)
  change _ = -((∫ u, test b L t (line cLine u) * LSeries (twistedCoeff χ) (line cLine u)) / twoπ)
  simp_rw [hu,mul_neg,integral_neg,neg_div,neg_neg]
  rfl

variable [NeZero q]

theorem L_analytic (χ : DC q) (hs : s ≠ 1 ∨ χ ≠ 1) : AnalyticAt ℂ χ.LFunction s := by
  rcases hs with hs|hχ
  · have hd : DifferentiableOn ℂ χ.LFunction {z : ℂ | z ≠ 1} :=
      fun z hz => (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt
    exact hd.analyticAt (isOpen_ne.mem_nhds hs)
  · exact (DirichletCharacter.differentiable_LFunction hχ).analyticAt _

theorem contour_cts (hb : Admissible b) (L : ℕ) (t : ℝ) (ha : Safe a) (ha' : a ≠ 1)
    (hn : ∀ u, χ.LFunction (line a u) ≠ 0) :
    Continuous (fun u => contour b L t χ (line a u)) := by
  refine (test_cts hb L t ha).mul (continuous_iff_continuousAt.mpr fun u => ?_)
  have h := L_analytic χ (.inl (show line a u ≠ 1 from ne_of_apply_ne Complex.re (by simpa)))
  have hc : ContinuousAt (logDeriv χ.LFunction) (line a u) :=
    h.deriv.continuousAt.div h.continuousAt (hn u)
  exact hc.comp (continuous_line a).continuousAt

theorem right_nonzero (χ : DC q) (u : ℝ) : χ.LFunction (line cLine u) ≠ 0 := by
  have hc : 1 < (line cLine u).re := by rw [line_re]; exact cLine_gt
  exact χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne Complex.re hc.ne')) hc.le

theorem right_int (hb : Admissible b) (hL : 0 < L) (t : ℝ) (χ : DC q) :
    Integrable (fun u => contour b L t χ (line cLine u)) := by
  have hs : Summable (LSeries.term (twistedCoeff χ) cLine) :=
    χ.LSeriesSummable_twist_vonMangoldt (by rw [Complex.ofReal_re]; exact cLine_gt)
  have hc : Safe cLine := safe_c
  refine ((test_int hb hL t hc).norm.mul_const (∑' n, ‖LSeries.term (twistedCoeff χ) cLine n‖)).mono'
    (contour_cts hb L t hc cLine_gt.ne' (right_nonzero χ)).aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [contour,norm_mul,← norm_neg (logDeriv ..),← neg_L_series χ
    (show 1 < (line cLine u).re by rw [line_re];exact cLine_gt)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : Summable (fun n => ‖LSeries.term (twistedCoeff χ) (line cLine u) n‖) := by
    simp_rw [term_norm]
    exact hs.norm
  have := norm_tsum_le_tsum_norm he
  simpa only [term_norm,LSeries] using this

end
end EHWindow
