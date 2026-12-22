module

public import ProofNotes.Radii
public import Windows.CriticalFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

/-! # Tail bounds at both new radii -/

def budget (b : ℝ) (L : ℕ) := X L^b / √(X L)

theorem budget_pos (b : ℝ) (L : ℕ) : 0 < budget b L := by
  have := X_pos L
  unfold budget
  positivity

theorem budget_eq (b : ℝ) (L : ℕ) :
    budget b L = Real.exp (b-1/2)^L := by
  rw [budget,Real.sqrt_eq_rpow,exp_scale,exp_scale,← Real.exp_sub,← Real.exp_natCast_mul]
  congr 1
  ring

theorem budget_le_one (hb : Admissible b) (L : ℕ) : budget b L ≤ 1 := by
  rw [budget_eq]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith [hb.2]))

theorem norm_kernel (b : ℝ) (L : ℕ) (t : ℝ) (ρ : ℂ) :
    ‖kernel b L t ρ‖ =
      budget b L * (Real.exp ((1-b)*ρ.re)/‖den b (ρ-t*I)‖)^L := by
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (X_pos _),F_base,norm_pow,
    norm_base,exp_scale,budget_eq,div_pow,div_pow,← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul,← Real.exp_natCast_mul,mul_div_assoc',mul_div_assoc',
    ← Real.exp_add,← Real.exp_add]
  simp
  congr 2
  ring

theorem edge_den (hb : Admissible b) {s : ℂ} (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (hu : edge b ≤ |s.im|) : Real.exp (1-b) ≤ ‖den b s‖ := by
  have hs := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
  rw [sinh_edge,div_le_iff₀ hb.h_pos,mul_comm,← abs_of_pos Real.pi_pos,← abs_mul,
    ← Real.abs_sinh] at hs
  have he : 1 < Real.exp (1-b) := Real.one_lt_exp_iff.mpr (by linarith [hb.2])
  have ha := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (by nlinarith),mul_pow,sq_abs,← mul_pow] at ha
  exact le_of_sq_le_sq (by linarith [den_core_sq hb h₀ h₁]) (norm_nonneg _)

/-- Uses only that the point is in the closed strip. -/
theorem kernel_edge (hb : Admissible b) (h₀ : 0 ≤ ρ.re) (h₁ : ρ.re ≤ 1)
    (hu : edge b ≤ |ρ.im-t|) : ‖kernel b L t ρ‖ ≤ budget b L := by
  have hh : Real.exp ((1-b)*ρ.re) ≤ ‖den b (ρ-t*I)‖ :=
    (Real.exp_le_exp.mpr (by nlinarith [hb.2] : (1-b)*ρ.re ≤ 1-b)).trans
      (edge_den hb (by simpa) (by simpa) (by simpa))
  rw [norm_kernel]
  exact mul_le_of_le_one_right (budget_pos _ _).le
    (pow_le_one₀ (by positivity) ((div_le_one (lt_of_lt_of_le (Real.exp_pos _) hh)).mpr hh))

/-- The extra saving on the central line uses its exact hyperbolic cosine. -/
theorem kernel_line (hb : Admissible b) (hz : ρ.re = 1/2)
    (hu : line b ≤ |ρ.im-t|) : ‖kernel b L t ρ‖ ≤ budget b L := by
  have hc : Real.cosh (π*line b) ≤ Real.cosh (π*(ρ.im-t)) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_pos (line_pos hb)]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  rw [cosh_line hb,div_le_iff₀ hb.h_pos] at hc
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (X_pos _),
    show (ρ-1/2).re = 0 by simp [hz],Real.rpow_zero,one_mul,
    F_line_norm b L (by simp [hz]),budget_eq]
  apply pow_le_pow_left₀ (by positivity)
  have he : Real.exp ((1-b)/2) ≤ |1+h b * Real.cosh (π*(ρ-t*I).im)| := by
    apply le_trans _ (le_abs_self _)
    simp
    linarith
  rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) he)]
  refine le_trans (b:=Real.exp (b-1/2)*Real.exp ((1-b)/2)) ?_
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_add,show b-1/2+(1-b)/2=b/2 by ring]

end
end EHWindow.Short
