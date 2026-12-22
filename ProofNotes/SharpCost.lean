module

public import ProofNotes.Truncation
public import Mathlib.Tactic.FunProp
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
variable {b t H U u σ : ℝ} {L : ℕ} {z : ℂ}

/-! # The exact cost of a single summand

We work with all points in the open strip, or all points on the central
line. A point here is not assumed to be a zero. This distinguishes a
limitation of a majorization from a limitation of the prime criterion.
-/

def point (σ u : ℝ) : ℂ := σ + u*I

@[simp] theorem point_re (σ u : ℝ) : (point σ u).re = σ := by simp [point]
@[simp] theorem point_im (σ u : ℝ) : (point σ u).im = u := by simp [point]

/-- Factor raised to the L-th power after removing the per-zero budget. -/
def rate (b : ℝ) (z : ℂ) : ℝ := Real.exp ((1-b)*z.re) / ‖den b z‖

theorem rate_pos (hb : Admissible b) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) :
    0 < rate b z :=
  div_pos (Real.exp_pos _) (zero_lt_one.trans_le (den_core hb h₀ h₁))

theorem rate_cont (hb : Admissible b) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) :
    ContinuousAt (rate b) z := by
  apply ContinuousAt.div
  · fun_prop
  · unfold den
    fun_prop
  · exact (zero_lt_one.trans_le (den_core hb h₀ h₁)).ne'

theorem shifted (b : ℝ) (L : ℕ) (t : ℝ) (z : ℂ) :
    ‖kernel b L t (z+t*I)‖ = budget b L * (rate b z)^L := by
  simp [norm_kernel,rate]

theorem right_sq (b u : ℝ) :
    ‖den b (point 1 u)‖^2 = 1 + (h b * Real.sinh (π*u))^2 := by
  rw [den_sq,point_re,point_im,mul_one,Real.sin_pi]
  ring

theorem middle_norm (hb : Admissible b) (hz : z.re = 1/2) :
    ‖den b z‖ = 1 + h b * Real.cosh (π*z.im) := by
  have hn := hb.h_pos
  have hc := Real.cosh_pos (π*z.im)
  have he : ‖den b z‖^2 = (1+h b * Real.cosh (π*z.im))^2 := by
    rw [den_completed,hz,show π*(1/2) = π/2 by ring,Real.sin_pi_div_two]
    ring
  exact le_antisymm (le_of_sq_le_sq he.le (by positivity))
    (le_of_sq_le_sq he.ge (norm_nonneg _))

/-- The worst point in the closed strip is on the right, at the smallest displacement. -/
theorem right_worst (hb : Admissible b) (hH : 0 ≤ H) (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1)
    (hu : H ≤ |z.im|) : rate b z ≤ rate b (point 1 H) := by
  have hn := zero_lt_one.trans_le (den_core (s := point 1 H) hb (by simp) (by simp))
  have hd : ‖den b (point 1 H)‖ ≤ ‖den b z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [right_sq]
    refine le_trans ?_ (den_core_sq hb h₀ h₁)
    have hg := Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
    have he : Real.sinh (π*|z.im|) = |Real.sinh (π*z.im)| := by
      rw [Real.abs_sinh,abs_mul,abs_of_pos Real.pi_pos]
    rw [he] at hg
    have hs : 0 ≤ Real.sinh (π*H) := Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hH)
    rw [mul_pow,mul_pow]
    have hw := pow_le_pow_left₀ hs hg 2
    rw [sq_abs] at hw
    exact add_le_add_right (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) _
  unfold rate
  refine div_le_div₀ (Real.exp_pos _).le ?_ hn hd
  rw [point_re,mul_one]
  exact Real.exp_le_exp.mpr (by nlinarith [hb.2])

theorem middle_worst (hb : Admissible b) (hH : 0 ≤ H) (hz : z.re = 1/2)
    (hu : H ≤ |z.im|) : rate b z ≤ rate b (point (1/2) H) := by
  have hn := zero_lt_one.trans_le
    (den_core (s:=point (1/2) H) hb (by simp) (by simp; norm_num))
  unfold rate
  refine div_le_div₀ (Real.exp_pos _).le ?_ hn ?_
  · simp [hz]
  · rw [middle_norm hb (point_re _ _),middle_norm hb hz,point_im]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hb.h_pos.le
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)



theorem right_crossing (hb : Admissible b) (hH : 0 ≤ H) :
    rate b (point 1 H) ≤ 1 ↔ edge b ≤ H := by
  have hn := zero_lt_one.trans_le (den_core (s:=point 1 H) hb (by simp) (by simp))
  rw [rate,point_re,mul_one,div_le_one hn]
  constructor
  · intro he
    have hc := pow_le_pow_left₀ (Real.exp_pos (1-b)).le he 2
    rw [right_sq] at hc
    apply le_of_mul_le_mul_left _ Real.pi_pos
    rw [← Real.sinh_le_sinh,sinh_edge,div_le_iff₀ hb.h_pos,mul_comm (Real.sinh _)]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hb.h_pos.le
       (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hH)), by linarith⟩
  · intro he
    exact edge_den hb (by simp) (by simp) (by simpa [abs_of_nonneg hH])

theorem middle_crossing (hb : Admissible b) (hH : 0 ≤ H) :
    rate b (point (1/2) H) ≤ 1 ↔ line b ≤ H := by
  have hn := zero_lt_one.trans_le
    (den_core (s:=point (1/2) H) hb (by simp) (by simp; norm_num))
  rw [rate,div_le_one hn,point_re,middle_norm hb (point_re _ _),point_im,
    show (1-b)*(1/2)=(1-b)/2 by ring]
  have hc : line b ≤ H ↔ Real.cosh (π*line b) ≤ Real.cosh (π*H) := by
    rw [Real.cosh_le_cosh,abs_mul,abs_mul,abs_of_pos (line_pos hb),abs_of_nonneg hH,
      abs_of_pos Real.pi_pos,mul_le_mul_iff_right₀ Real.pi_pos]
  rw [hc,cosh_line hb,div_le_iff₀ hb.h_pos]
  constructor <;> intro he <;> linarith

end
end EHWindow.Short
