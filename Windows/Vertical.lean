module

public import Windows.Tails
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import ErdosGRH.Bridge.ContourShift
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

/-! # Vertical integrals and polynomial factors -/

def line (σ u : ℝ) : ℂ := σ + u*I
@[simp] theorem line_re (σ u : ℝ) : (line σ u).re = σ := by simp [line]
@[simp] theorem line_im (σ u : ℝ) : (line σ u).im = u := by simp [line]
@[simp] theorem line_parts (s : ℂ) : line s.re s.im = s := Complex.re_add_im _
@[fun_prop] theorem continuous_line (σ : ℝ) : Continuous (line σ) := by unfold line; fun_prop

def twoπ : ℂ := 2 * π
theorem twoπ_ne : twoπ ≠ 0 := by
  unfold twoπ
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
theorem twoπ_norm : ‖twoπ‖ = 2*π := by simp [twoπ]

def vertical (σ : ℝ) (g : ℂ → ℂ) := (∫ u : ℝ, g (line σ u)) / twoπ

theorem exp_abs_int {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-(c*|x|))) := by
  rw [← integrableOn_univ, ← (show Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ from Set.Iic_union_Ioi),integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic hc 0).congr_fun _ measurableSet_Iic
    intro x hx
    dsimp
    rw [abs_of_nonpos hx,mul_neg,neg_neg]
  · apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp
    rw [abs_of_pos hx,neg_mul]

theorem exp_abs_lim {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => Real.exp (-(c*|x|))) (cocompact ℝ) (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    exact tendsto_norm_cocompact_atTop
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.const_mul_atTop hc)

theorem exp_abs_integrable : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  simpa using exp_abs_int (show (0:ℝ) < 1 by norm_num)

theorem pow_exp_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^k * Real.exp (-x) ≤ k.factorial := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hx k)

theorem weight_exp (k : ℕ) (u : ℝ) :
    (1+|u|)^k * Real.exp (-|u|) ≤
      (2^k * (k.factorial : ℝ) * Real.exp (1/2)) * Real.exp (-(1/2*|u|)) := by
  have h := pow_exp_bound k (show 0 ≤ (1+|u|)/2 by positivity)
  have he : (1+|u|)^k = 2^k * ((1+|u|)/2)^k := by
    rw [← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,show -|u| = -((1+|u|)/2) + (1/2 + -(1/2*|u|)) by ring,Real.exp_add,
    Real.exp_add (1/2)]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^k))
    (mul_nonneg (Real.exp_pos (1/2)).le (Real.exp_pos (-(1/2*|u|))).le) using 1 <;> ring

theorem weight_exp_integrable (k : ℕ) :
    Integrable (fun u : ℝ => (1+|u|)^k * Real.exp (-|u|)) := by
  refine ((exp_abs_int (by norm_num : (0:ℝ) < 1/2)).const_mul
    (2^k * (k.factorial:ℝ) * Real.exp (1/2))).mono'
      (by fun_prop) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+|u|)^k * Real.exp (-|u|))]
  exact weight_exp k u

theorem weight_exp_limit (k : ℕ) :
    Tendsto (fun u : ℝ => (1+|u|)^k * Real.exp (-|u|)) (cocompact ℝ) (𝓝 0) :=
  squeeze_zero (fun _ => by positivity) (weight_exp k)
    (by simpa using (exp_abs_lim (by norm_num : (0:ℝ) < 1/2)).const_mul (2^k * (k.factorial:ℝ) * Real.exp (1/2)))

theorem vertical_eq_of_decay {g : ℂ → ℂ} {a c K : ℝ} {k : ℕ}
    (ha : Safe a) (hc : Safe c)
    (hd : ∀ s : ℂ, Safe s.re → DifferentiableAt ℂ g s)
    (hn : ∀ s : ℂ, Safe s.re → ‖g s‖ ≤ K * ((1+|s.im|)^k * Real.exp (-|s.im|))) :
    vertical a g = vertical c g := by
  have h (u v : ℝ) (hu : Safe u) (hv : Safe v) (huv : u ≤ v) : vertical u g = vertical v g := by
    have hs (s : ℂ) (h₁ : u ≤ s.re) (h₂ : s.re ≤ v) : Safe s.re :=
      ⟨hu.1.trans h₁,h₂.trans hv.2⟩
    unfold vertical line
    congr 1
    exact ErdosGRH.integral_vertical_eq_of_strip huv
      (fun s h₁ h₂ => hd s (hs s h₁ h₂)) ((weight_exp_integrable k).const_mul K)
      (by simpa using (weight_exp_limit k).const_mul K)
      (fun s h₁ h₂ => hn s (hs s h₁ h₂))
  rcases le_total a c with h'|h'
  · exact h a c ha hc h'
  · exact (h c a hc ha h').symm

theorem line_int_of_decay {g : ℂ → ℂ} {a K : ℝ} {k : ℕ} (ha : Safe a)
    (hd : ∀ s : ℂ, Safe s.re → DifferentiableAt ℂ g s)
    (hn : ∀ s : ℂ, Safe s.re → ‖g s‖ ≤ K * ((1+|s.im|)^k * Real.exp (-|s.im|))) :
    Integrable (fun u => g (line a u)) := by
  have hc : Continuous (fun u => g (line a u)) := continuous_iff_continuousAt.mpr fun u =>
    (hd _ (show Safe (line a u).re by simpa)).continuousAt.comp (continuous_line a).continuousAt
  refine ((weight_exp_integrable k).const_mul K).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  simpa using hn (line a u) (by simpa)

end
end EHWindow
