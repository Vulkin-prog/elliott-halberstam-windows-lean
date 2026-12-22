module

public import Windows.Angles
public import Windows.Centred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x y θ A B k σ : ℝ} {q n L : ℕ}

open Complex (I)
variable {M i j : ℕ}

theorem trig_scale (k A : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ (L:ℝ)^B ∧
      ∀ f : ℝ → ℂ, (∀ u v, ‖f u-f v‖ ≤ (L:ℝ)^k * |u-v|) →
        ∀ x : ℝ, |x| ≤ L → ‖trig L M f x - f x‖ ≤ (L:ℝ)^(-A) := by
  let r := max (k+2+A) 1
  have hr : 1 ≤ r := le_max_right ..
  refine ⟨r*2+1,by linarith,?_⟩
  filter_upwards [eventually_real 16] with L hl
  have hp : (0:ℝ) < L := by linarith
  have hL : 0 < L := Nat.cast_pos.mp hp
  let M := ⌈(L:ℝ)^(r*2)⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  refine ⟨M,hm,?_,?_⟩
  · rw [Real.rpow_add_one hp.ne']
    have h := Real.one_le_rpow (by linarith : 1 ≤ (L:ℝ)) (by linarith : 0 ≤ r*2)
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by nlinarith)
  intro f hf x hx
  have he : (L:ℝ)^r ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    have hh : (L:ℝ)^(r*2) ≤ (M:ℝ) := Nat.le_ceil _
    rw [Real.rpow_mul hp.le,Real.rpow_two] at hh
    exact hh
  apply (trig_close hL hm (by positivity) hf hx).trans
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← Real.rpow_add hp]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (L:ℝ))
    (show k+2 ≤ -A+r by linarith [le_max_left (k+2+A) (1:ℝ)]))
  rw [Real.rpow_add hp,Real.rpow_two,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def logY (b : ℝ) (L n : ℕ) := argX L n - L*d b

theorem logY_eq (b : ℝ) (L : ℕ) (hn : 0 < n) :
    logY b L n = Real.log n - Real.log (Y b L) := by
  rw [log_Y,logY,argX_eq L hn]
  ring

theorem exp_logY (b : ℝ) (L : ℕ) (hn : 0 < n) :
    Real.exp (logY b L n) = n/Y b L := by
  rw [logY_eq _ _ hn,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (Y_pos ..)]

def response (b : ℝ) (L : ℕ) (a : UnitClass q) (f : ℝ → ℂ) :=
  ∑ n ∈ cut L, (coeff a n:ℂ)*W b L (n/X L)*f (logY b L n)

theorem mode_sample (b : ℝ) (L i j n : ℕ) :
    W b L (n/X L) * mode (circle L (logY b L n)) i j =
      Complex.exp (freq L i j*I*(L*d b:ℝ)) * sample b L (freq L i j) n := by
  rw [mode_circle,logY,argX,sample,Wt,← mul_assoc,← Complex.exp_add,mul_comm (W ..)]
  congr 2
  push_cast
  ring

theorem response_trig (b : ℝ) (L M : ℕ) (a : UnitClass q) (f : ℝ → ℂ) :
    response b L a (trig L M f) =
      ∑ i ∈ range M, ∑ j ∈ range M,
        trigCoeff M (fun m => f (abscissa L M m)) i j *
          Complex.exp (freq L i j*I*(L*d b:ℝ)) * discrete b L (freq L i j) a := by
  unfold response trig discrete
  simp only [interpolate_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun n hn => ?_
  rw [mul_left_comm _ (trigCoeff ..),mul_assoc (coeff a n:ℂ),mode_sample]
  ring

theorem phase_norm (x y : ℝ) : ‖Complex.exp (x*I*y)‖ = 1 := by
  simp [Complex.norm_exp]

theorem response_le {f : ℝ → ℂ} {C : ℝ} (hm : 0 < M) (hc : 0 ≤ C)
    (hf : ∀ w, ‖f w‖ ≤ C) (b : ℝ) (L : ℕ) (a : UnitClass q) :
    ‖response b L a (trig L M f)‖ ≤
      ∑ i ∈ range M, ∑ j ∈ range M, C * discreteMax b L (freq L i j) q := by
  rw [response_trig]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun j _ => ?_))
  rw [norm_mul,norm_mul,phase_norm,mul_one]
  exact mul_le_mul (trigCoeff_le hm hc (fun _ _ => hf _) _ _)
    (norm_le_maxNorm _ _) (norm_nonneg _) hc

end
end EHWindow
