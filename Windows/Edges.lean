module

public import Windows.Smooth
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


theorem one_edge [NeZero q] (a : UnitClass q) (L : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hy : 0 ≤ y) :
    ∑ n ∈ cut L, (if (n:ℝ) ∈ Set.Icc (y-z) y then |coeff a n| else 0) ≤
      (z/φ q + 2)*(4000*L) := by
  rw [← sum_filter]
  have h := interval_coeff (L:=L) a hy (sub_le_self _ hz)
    (S:=(cut L).filter fun n => (n:ℝ) ∈ Set.Icc (y-z) y)
    (fun _ hn => (mem_filter.mp hn).2) (filter_subset _ _)
  rwa [sub_sub_cancel] at h

theorem two_edges (hb : Admissible b) (D : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q] (a : UnitClass q), ∀ y, 0 ≤ y →
      y ≤ Y b L * Real.exp 2 →
      |prefixSum y a - smoothed b L ((L:ℝ)^D) y a| ≤
        (Y b L * (L:ℝ)^(-D)/φ q + 2) * (8000*L) := by
  filter_upwards [extra_scale D,Y_le_ceiling hb,eventually_gt_atTop 0]
    with L he hL hp q _ a y hy hu
  let z := Y b L * (L:ℝ)^(-D)
  have ht := Y_pos b L
  have hz : 0 ≤ z := by unfold z; positivity
  have hh := add_le_add (one_edge a L hz hz) (one_edge a L hz hy)
  rw [prefix_cut a (hu.trans hL),smoothed,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (hh.trans_eq (by unfold z; ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn' := (mem_moduli.mp hn).1
  let c := gate L ((L:ℝ)^D) (y/Y b L) (logY b L n)
  by_cases hm : (n:ℝ) ≤ y
  · rw [ite_eq_left hm]
    have hc : |coeff a n - coeff a n * c| ≤ |coeff a n| := by
      conv_lhs => arg 1; lhs; rw [← mul_one (coeff a n)]
      rw [← mul_sub,abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      have h := gate_mem L ((L:ℝ)^D) (y/Y b L) (logY b L n)
      unfold c
      rw [abs_le]
      constructor <;> linarith [h.1,h.2]
    by_cases hw : (n:ℝ) ≤ z
    · have h₁ : (n:ℝ) ∈ Set.Icc (z-z) z := ⟨by rw [sub_self]; positivity,hw⟩
      rw [ite_eq_left h₁]
      exact hc.trans (le_add_of_nonneg_right (by split <;> positivity))
    by_cases hw' : y-z ≤ (n:ℝ)
    · rw [ite_eq_left (show (n:ℝ) ∈ Set.Icc (y-z) y from ⟨hw',hm⟩)]
      exact hc.trans (le_add_of_nonneg_left (by split <;> positivity))
    rw [gate_in he hn' (not_le.mp hw).le (not_le.mp hw').le hp,mul_one,sub_self,abs_zero]
    split <;> split <;> positivity
  · have h₁ : y/Y b L ≤ Real.exp 2 := (div_le_iff₀ ht).mpr (by rwa [mul_comm])
    have h₂ : y/Y b L ≤ Real.exp (logY b L n) := by
      rw [exp_logY _ _ hn']
      exact div_le_div_of_nonneg_right (not_le.mp hm).le ht.le
    rw [ite_eq_right hm,gate_upper (by positivity) h₁ h₂,mul_zero,sub_zero,abs_zero]
    split <;> split <;> positivity

theorem Y_ge_X (hb : Admissible b) (L : ℕ) : X L ≤ Y b L :=
  Real.self_le_rpow_of_one_le (X_one _) (by linarith [hb.d_pos])

theorem edge_sum (hb : Admissible b) (A : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ (a : ∀ q, UnitClass q) (y : ℕ → ℝ),
      (∀ q ∈ moduli (Q b L), y q ∈ Set.Icc 0 (Y b L * Real.exp 2)) →
      ∑ q ∈ moduli (Q b L),
        |prefixSum (y q) (a q) - smoothed b L ((L:ℝ)^(A+7)) (y q) (a q)| ≤
        Y b L*(L:ℝ)^(-A) := by
  filter_upwards [two_edges hb (A+7),eventually_real 16000,
    R_saving hb 1 0 (A+7)] with L ht hl hr a y hy
  have hp := Y_pos b L
  have hn : (0:ℝ) < L := by linarith
  rw [Real.rpow_zero,one_mul,mul_one] at hr
  refine weighted_sum_saving hb (by linarith) hp.le fun q hq => ?_
  have := moduli_nz hq
  have hφ := φ_pos (q:=q)
  apply (mul_le_mul_of_nonneg_left (ht (a q) _ (hy q hq).1 (hy q hq).2) hφ.le).trans
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hφ.ne',add_mul]
  have he : φ q ≤ Y b L*(L:ℝ)^(-(A+7)) := (φ_le q).trans
    (((mem_moduli.mp hq).2.trans (Q_le_R ..)).trans
      (hr.trans (mul_le_mul_of_nonneg_right (Y_ge_X hb _) (by positivity))))
  apply rpow_two_terms hp.le (by linarith)
  · rw [show A+7=A+4+1+2 by ring]
    exact power_absorb hp.le hn le_rfl (by positivity) (by rw [Real.rpow_two]; nlinarith)
  · rw [mul_assoc]
    rw [show A+7=A+4+1+2 by ring] at he
    exact power_absorb hp.le hn he (by positivity) (by rw [Real.rpow_two]; nlinarith)

end
end EHWindow
