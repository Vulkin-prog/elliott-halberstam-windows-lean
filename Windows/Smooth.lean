module

public import Windows.Divide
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
variable {b t x y u v w H A D : ℝ} {q n L : ℕ}


/-! # Simultaneous recovery of smoothed intervals at one scale -/

def smoothed (b : ℝ) (L : ℕ) (H y : ℝ) (a : UnitClass q) :=
  ∑ n ∈ cut L, coeff a n * gate L H (y/Y b L) (logY b L n)

theorem smooth_eq (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ H, 0 ≤ H → ∀ y, y ≤ Y b L * Real.exp 2 →
      ∀ {q : ℕ} (a : UnitClass q), response b L a (divider b L H (y/Y b L)) =
        ((X L/Y b L : ℝ):ℂ) * (smoothed b L H y a:ℂ) := by
  filter_upwards [divider_eq hb] with L he H hH y hy q a
  rw [response,smoothed,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hu : y / Y b L ≤ Real.exp 2 := (div_le_iff₀ (Y_pos ..)).mpr (by rwa [mul_comm])
  rw [mul_assoc,he H hH _ hu n (mem_moduli.mp hn).1,Complex.ofReal_mul,mul_left_comm]

theorem smooth_test (hb : Admissible b) (h : Weighted b (Q b)) (A : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ L : ℕ in atTop, ∀ (a : ∀ q, UnitClass q) (y : ℕ → ℝ),
      (∀ q ∈ moduli (Q b L), y q ≤ Y b L * Real.exp 2) →
      ∑ q ∈ moduli (Q b L), |smoothed b L ((L:ℝ)^D) (y q) (a q)| ≤ Y b L*(L:ℝ)^(-A) := by
  filter_upwards [smooth_eq hb,response_test hb h A (D+5),divider_regular hb hD]
    with L he hr hf a y hy
  let g := fun q => divider b L ((L:ℝ)^D) (y q / Y b L)
  have hu (q : ℕ) (hq : q ∈ moduli (Q b L)) : y q/Y b L ≤ Real.exp 2 :=
    (div_le_iff₀ (Y_pos ..)).mpr (by rw [mul_comm]; exact hy q hq)
  have hh := hr a g (fun q hq => (hf _ (hu _ hq)).1) (fun q hq => (hf _ (hu _ hq)).2)
  have hx := X_pos L
  have hp := Y_pos b L
  apply le_of_mul_le_mul_left _ (div_pos hx hp)
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_sum]
  apply le_trans _ hh
  refine sum_le_sum fun q hq => ?_
  unfold g
  rw [he _ (by positivity) _ (hy _ hq),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hx hp),Complex.norm_real,Real.norm_eq_abs]

theorem Y_le_ceiling (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, Y b L * Real.exp 2 ≤ ceilingX L := by
  filter_upwards [eventually_real 1] with L hl
  rw [Y,ceilingX,exp_scale,exp_scale,← Real.exp_add,Real.exp_le_exp]
  nlinarith [hb.d_lt]

theorem extra_scale (D : ℝ) :
    ∀ᶠ L : ℕ in atTop, Real.exp (1-width L) ≤ (L:ℝ)^(-D) := by
  filter_upwards [exp_save (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) D,
    width_tends.eventually (eventually_ge_atTop 2)] with L he hl
  rw [← Real.sqrt_eq_rpow] at he
  apply le_trans _ he
  rw [Real.exp_le_exp]
  unfold width at *
  linarith

theorem gate_in (hL : Real.exp (1-width L) ≤ (L:ℝ)^(-D)) (hn : 0 < n)
    (hl : Y b L*(L:ℝ)^(-D) ≤ (n:ℝ)) (hu : (n:ℝ) ≤ y - Y b L*(L:ℝ)^(-D))
    (hL' : 0 < L) :
    gate L ((L:ℝ)^D) (y/Y b L) (logY b L n) = 1 := by
  have hp := Y_pos b L
  have hh := (Real.rpow_pos_of_pos (by positivity : 0 < (L:ℝ)) D)
  apply gate_one hh.le
  · rw [← Real.exp_le_exp,exp_logY _ _ hn,le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_left hL hp.le).trans hl
  · rw [exp_logY _ _ hn,← sub_div,← mul_div_assoc,le_div_iff₀ hp,one_mul]
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv] at hu
    exact (div_le_iff₀ hh).mp (by linarith) |>.trans_eq (mul_comm ..)

theorem prefix_cut (a : UnitClass q) (hy : y ≤ ceilingX L) :
    prefixSum y a = ∑ n ∈ cut L, (if (n:ℝ) ≤ y then coeff a n else 0) := by
  rw [prefixSum,← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter,cut,mem_moduli]
  exact ⟨fun h => ⟨⟨h.1,h.2.trans hy⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end
end EHWindow
