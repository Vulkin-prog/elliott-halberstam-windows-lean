module

public import Windows.Interpolate
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open Complex (I)
variable {M i j L : ℕ} {a z : ℂ} {x y C K : ℝ}


/-! # Heights and the finite trigonometric approximation -/

def circle (L : ℕ) (w : ℝ) := Complex.exp (↑(-w/L:ℝ) * I)
def abscissa (L M m : ℕ) := -(L:ℝ) * (node M m).arg
def freq (L i j : ℕ) : ℝ := ((i:ℝ)-j)/L

theorem circle_norm (L : ℕ) (x : ℝ) : ‖circle L x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem circle_abscissa (hL : 0 < L) (hp : 0 < M) (m : ℕ) :
    circle L (abscissa L M m) = node M m := by
  have he := Complex.norm_mul_exp_arg_mul_I (node M m)
  rw [node_norm hp,Complex.ofReal_one,one_mul] at he
  rw [circle,abscissa,neg_mul,neg_neg,mul_div_cancel_left₀ _ (by positivity)]
  exact he

theorem abs_abscissa (L M m : ℕ) : |abscissa L M m| ≤ L*π := by
  rw [abscissa,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (Nat.cast_nonneg _)

theorem chord_lower (hx : |x| ≤ 1+π) :
    |x| ≤ 8*‖Complex.exp (I*x)-1‖ := by
  have h₃ := Real.pi_gt_three
  have h₄ : π < 4 := by linarith [Real.pi_lt_d2]
  have h : |x/2| = |x|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith : |x/2| ≤ π),h,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have he (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ π/2) : v/2 ≤ Real.sin v := by
    apply le_trans _ (Real.mul_le_sin hv hv')
    rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]
    nlinarith
  rcases le_total (|x|/2) (π/2) with h₀|h₀
  · linarith [he _ (by positivity) h₀,abs_nonneg x]
  · have hh := he (π-|x|/2) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at hh
    linarith

theorem chord_log (hL : 0 < L) (hx : |x| ≤ L) (hy : |y| ≤ (L:ℝ)*π) :
    |x-y| ≤ (8*L)*‖circle L x - circle L y‖ := by
  have hl : (0:ℝ) < L := by positivity
  have he : |(y-x)/L| ≤ 1+π := by
    rw [abs_div,abs_of_pos hl,div_le_iff₀ hl]
    linarith [abs_sub y x]
  have hm := chord_lower he
  have hc : Complex.exp (I*↑((y-x)/L:ℝ)) = circle L x / circle L y := by
    rw [circle,circle,← Complex.exp_sub]
    congr 1
    push_cast
    ring
  have hn : circle L y ≠ 0 := Complex.exp_ne_zero _
  rw [hc,div_sub_one hn,norm_div,circle_norm,div_one,abs_div,abs_of_pos hl,
    div_le_iff₀ hl,abs_sub_comm y] at hm
  linarith

theorem mode_circle (L i j : ℕ) (w : ℝ) :
    mode (circle L w) i j = Complex.exp (-(freq L i j*I)*w) := by
  rw [mode,circle,← Complex.exp_natCast_mul,← Complex.exp_natCast_mul,← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_natCast,Complex.conj_ofReal,Complex.conj_I]
  unfold freq
  push_cast
  ring

theorem freq_grid {B : ℝ} (hM : (M:ℝ) ≤ (L:ℝ)^(B+1)) (hi : i ∈ range M) (hj : j ∈ range M) :
    freq L i j ∈ Grid L B := by
  refine mem_grid.mpr ⟨(i:ℤ)-j,?_,by simp [freq]⟩
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le
  have h₂ := Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hj).le
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]

def trig (L M : ℕ) (f : ℝ → ℂ) (w : ℝ) :=
  interpolate M (fun m => f (abscissa L M m)) (circle L w)

theorem trig_norm {f : ℝ → ℂ} (hp : 0 < M) (h : ∀ w, ‖f w‖ ≤ C) (L : ℕ) (w : ℝ) :
    ‖trig L M f w‖ ≤ C := interpolate_bound hp (circle_norm ..) (fun _ _ => h _)

theorem trig_close {f : ℝ → ℂ} (hL : 0 < L) (hp : 0 < M) (hK : 0 ≤ K)
    (h : ∀ u v, ‖f u-f v‖ ≤ K*|u-v|) (hx : |x| ≤ L) :
    ‖trig L M f x - f x‖ ≤ (K * (8*L)) * (2/Real.sqrt M) := by
  refine interpolate_close hp (circle_norm ..) (by positivity) (fun m _ => ?_)
  rw [← circle_abscissa hL hp m,mul_assoc]
  apply (h _ _).trans
  rw [abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (chord_log hL hx (abs_abscissa ..)) hK

end
end EHWindow
