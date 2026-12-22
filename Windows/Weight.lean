module

public import Windows.Vertical
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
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

/-! # Mellin inversion and differentiation on three lines -/

variable {b σ a v u : ℝ} {k L : ℕ} {s : ℂ}

def integrand (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (v : ℝ) (s : ℂ) :=
  ((σ:ℂ)-s)^k * F b L s * Complex.exp (v*((σ:ℂ)-s))

def logWeight (b : ℝ) (L : ℕ) (v : ℝ) := vertical 1 (integrand b L 0 0 v)
def W (b : ℝ) (L : ℕ) (y : ℝ) := logWeight b L (Real.log y)
def Wt (b : ℝ) (L : ℕ) (t y : ℝ) := Complex.exp (-(t*I)*Real.log y) * W b L y
def profile (b : ℝ) (L : ℕ) (σ v : ℝ) := (Real.exp (σ*v):ℂ) * W b L (Real.exp v)

theorem safe_zero : Safe 0 := by unfold Safe; norm_num
theorem safe_one : Safe 1 := by unfold Safe; norm_num
theorem safe_half : Safe (1/2) := by unfold Safe; norm_num
theorem safe_c : Safe (1+1/100) := by unfold Safe; norm_num
theorem safe_core (h₀ : 0 ≤ σ) (h₁ : σ ≤ 1) : Safe σ := ⟨by linarith,by linarith⟩
theorem Safe.abs_le (hs : Safe σ) : |σ| ≤ 2 :=
  _root_.abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem norm_Wt (b : ℝ) (L : ℕ) (t y : ℝ) : ‖Wt b L t y‖ = ‖W b L y‖ := by
  simp [Wt,Complex.norm_exp]

theorem W_exp (b : ℝ) (L : ℕ) (v : ℝ) : W b L (Real.exp v) = logWeight b L v := by
  rw [W,Real.log_exp]

theorem norm_profile (b : ℝ) (L : ℕ) (σ v : ℝ) :
    ‖profile b L σ v‖ = Real.exp (σ*v) * ‖logWeight b L v‖ := by
  rw [profile,W_exp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem profile_zero (b : ℝ) (L : ℕ) : profile b L 0 = logWeight b L := by
  ext v
  simp [profile,W_exp]

theorem integrate_d (hb : Admissible b) (L : ℕ) (σ : ℝ) (k : ℕ) (v : ℝ) (hs : Safe s.re) :
    DifferentiableAt ℂ (integrand b L σ k v) s := by
  have := d_F hb L hs
  unfold integrand
  fun_prop

theorem norm_integrand (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (v : ℝ) (s : ℂ) :
    ‖integrand b L σ k v s‖ = ‖(σ:ℂ)-s‖^k * ‖F b L s‖ * Real.exp (v*(σ-s.re)) := by
  simp [integrand,Complex.norm_exp]

theorem integrand_bound (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ)
    (k : ℕ) (v : ℝ) (s : ℂ) (hs : Safe s.re) :
    ‖integrand b L σ k v s‖ ≤ (4^k * (6^L * Real.exp (T b)) * Real.exp (|v| * 4)) *
      ((1+|s.im|)^k * Real.exp (-|s.im|)) := by
  have ha : |σ - s.re| ≤ 4 := (abs_sub ..).trans (by linarith [hσ.abs_le,hs.abs_le])
  have hd : ‖(σ:ℂ)-s‖ ≤ 4*(1+|s.im|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg]
    linarith [abs_nonneg s.im]
  have hv : v*(σ-s.re) ≤ |v| * 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  rw [norm_integrand]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd k) (F_decay hb hL hs)
    (norm_nonneg _) (by positivity)) (Real.exp_le_exp.mpr hv) (Real.exp_pos _).le
    (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

theorem integrand_int (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ)
    (k : ℕ) (v : ℝ) (ha : Safe a) :
    Integrable (fun u => integrand b L σ k v (line a u)) :=
  line_int_of_decay ha (fun _ => integrate_d hb L σ k v) (integrand_bound hb hL hσ k v)

theorem vertical_shift (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ) (k : ℕ) (v : ℝ)
    (ha : Safe a) {c : ℝ} (hc : Safe c) :
    vertical a (integrand b L σ k v) = vertical c (integrand b L σ k v) :=
  vertical_eq_of_decay ha hc (fun _ => integrate_d hb L σ k v) (integrand_bound hb hL hσ k v)

theorem logWeight_line (hb : Admissible b) (hL : 0 < L) (ha : Safe a) (v : ℝ) :
    logWeight b L v =
      (∫ u : ℝ, F b L (line a u) * Complex.exp (-(line a u)*v)) / twoπ := by
  rw [logWeight,vertical_shift hb hL safe_zero _ _ safe_one ha]
  simp [vertical,integrand,mul_comm (v:ℂ)]

theorem profile_line (hb : Admissible b) (hL : 0 < L) (σ v : ℝ) (ha : Safe a) :
    profile b L σ v = vertical a (integrand b L σ 0 v) := by
  rw [profile,W_exp,logWeight_line hb hL ha,vertical,← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integrand,pow_zero,one_mul,Complex.ofReal_exp,Complex.ofReal_mul,mul_left_comm,
    ← Complex.exp_add]
  congr 2
  ring

theorem integrand_deriv (b : ℝ) (L : ℕ) (σ : ℝ) (k : ℕ) (v : ℝ) (s : ℂ) :
    HasDerivAt (fun v => integrand b L σ k v s) (integrand b L σ (k+1) v s) v := by
  have h : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 v := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using!
      (Complex.ofRealCLM.hasDerivAt (x := v))
  unfold integrand
  convert ((h.mul_const ((σ:ℂ)-s)).cexp.const_mul (((σ:ℂ)-s)^k * F b L s)) using 1
  ring

theorem vertical_deriv (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ)
    (k : ℕ) (v : ℝ) :
    HasDerivAt (fun v => vertical σ (integrand b L σ k v))
      (vertical σ (integrand b L σ (k+1) v)) v := by
  let G := fun n v u => integrand b L σ n v (line σ u)
  have hi (n : ℕ) (x : ℝ) : Integrable (G n x) := integrand_int hb hL hσ n x hσ
  have hd (u x : ℝ) : ‖G (k+1) x u‖ ≤ ‖G (k+1) 0 u‖ := by
    simp [G,norm_integrand]
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G k) (F' := G (k+1)) (bound := fun u => ‖G (k+1) 0 u‖)
    (x₀ := v) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun y => (hi k y).aestronglyMeasurable) (hi k v)
    (hi _ v).aestronglyMeasurable (Eventually.of_forall fun u x _ => hd u x)
    (hi (k+1) 0).norm (Eventually.of_forall fun u x _ => integrand_deriv ..)
  exact he.2.div_const twoπ

theorem profile_deriv_line (hb : Admissible b) (hL : 0 < L) (hσ : Safe σ)
    (k : ℕ) (v : ℝ) (ha : Safe a) :
    iteratedDeriv k (profile b L σ) v = vertical a (integrand b L σ k v) := by
  induction k generalizing v a with
  | zero => rw [iteratedDeriv_zero, profile_line hb hL σ v ha]
  | succ k ih =>
    rw [iteratedDeriv_succ,funext (fun x => ih x hσ), (vertical_deriv hb hL hσ k v).deriv]
    exact vertical_shift hb hL hσ _ _ hσ ha

end
end EHWindow
