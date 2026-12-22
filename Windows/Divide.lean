module

public import Windows.Ramps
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


def divider (b : ℝ) (L : ℕ) (H u w : ℝ) :=
  (gate L H u w : ℂ)*inverseWeight b L w

theorem product_lip {a c v w : ℂ} {B K : ℝ} (hc : ‖c‖ ≤ 1) (hK : 0 ≤ K)
    (hv : a ≠ 0 → ‖v‖ ≤ B) (hw : c ≠ 0 → ‖w‖ ≤ B)
    (hd : a ≠ 0 → c ≠ 0 → ‖v-w‖ ≤ K) :
    ‖a*v - c*w‖ ≤ ‖a-c‖*B + K := by
  by_cases ha : a = 0
  · rw [ha,zero_mul,zero_sub,zero_sub,norm_neg,norm_neg,norm_mul]
    by_cases h : c = 0
    · simpa only [h,norm_zero,zero_mul,zero_add] using hK
    · exact (mul_le_mul_of_nonneg_left (hw h) (norm_nonneg _)).trans (le_add_of_nonneg_right hK)
  by_cases h : c = 0
  · rw [h,zero_mul,sub_zero,sub_zero,norm_mul]
    exact (mul_le_mul_of_nonneg_left (hv ha) (norm_nonneg _)).trans (le_add_of_nonneg_right hK)
  exact (mul_distance ..).trans (add_le_add (mul_le_mul_of_nonneg_left (hv ha) (norm_nonneg _))
    ((mul_le_mul hc (hd ha h) (norm_nonneg _) zero_le_one).trans_eq (one_mul K)))

theorem divider_regular (hb : Admissible b) (hD : 0 ≤ D) :
    ∀ᶠ L : ℕ in atTop, ∀ u, u ≤ Real.exp 2 →
      (∀ w, ‖divider b L ((L:ℝ)^D) u w‖ ≤ (L:ℝ)^2) ∧
      (∀ x y, ‖divider b L ((L:ℝ)^D) u x - divider b L ((L:ℝ)^D) u y‖ ≤
        (L:ℝ)^(D+5) * |x-y|) := by
  filter_upwards [regular_inverse hb,width_tends.eventually (eventually_ge_atTop 2),
    eventually_real 12] with L he hl hL u hu
  let H := (L:ℝ)^D
  have hp : (0:ℝ) < L := by linarith
  have hH : 1 ≤ H := Real.one_le_rpow (by linarith) hD
  have hs (w : ℝ) (h : (gate L H u w:ℂ) ≠ 0) : inside L w :=
    gate_support hl (by linarith) hu (Complex.ofReal_ne_zero.mp h)
  have hg (w : ℝ) : ‖(gate L H u w:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gate_mem ..).1]
    exact (gate_mem ..).2
  constructor
  · intro w
    unfold divider
    rw [norm_mul]
    by_cases h : (gate L H u w:ℂ) = 0
    · change ‖(gate L H u w:ℂ)‖ * _ ≤ _
      rw [h,norm_zero,zero_mul]
      positivity
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg w)).trans (he.1 _ (hs _ h))
  · intro x y
    apply (product_lip (hg y) (by positivity)
      (fun h => he.1 x (hs _ h)) (fun h => he.1 y (hs _ h))
      (fun h h' => he.2 x y (hs x h) (hs y h'))).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (add_le_add (mul_le_mul_of_nonneg_right (gate_lip hH L u x y) (by positivity))
      le_rfl).trans
    rw [Real.rpow_add hp,Real.rpow_ofNat,mul_right_comm (10*H),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change 10*H*(L:ℝ)^2 + (L:ℝ)^4 ≤ H * (L:ℝ)^5
    have hh := pow_le_pow_right₀ (by linarith : 1 ≤ (L:ℝ)) (by decide : 2 ≤ 4)
    apply le_trans (b := H * (11*(L:ℝ)^4))
    · nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ H),
        le_mul_of_one_le_left (by positivity : 0 ≤ (L:ℝ)^4) hH]
    · apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [pow_succ _ 4,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem massProfile_logY (b : ℝ) (L : ℕ) (hn : 0 < n) :
    massProfile b L (logY b L n) = ((n:ℝ)/X L:ℝ) * W b L (n/X L) := by
  rw [massProfile,logY,add_sub_cancel,profile,one_mul,argX_exp _ hn]

theorem divider_eq (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ H, 0 ≤ H → ∀ u, u ≤ Real.exp 2 → ∀ n : ℕ, 0 < n →
      W b L (n/X L) * divider b L H u (logY b L n) =
        ((X L/Y b L:ℝ):ℂ) * (gate L H u (logY b L n) : ℂ) := by
  filter_upwards [mass_lower hb,width_tends.eventually (eventually_ge_atTop 2)]
    with L he hl H hH u hu n hn
  by_cases h : gate L H u (logY b L n) = 0
  · simp [divider,h]
  have hh := he _ (gate_support hl hH hu h).1
  have h' : massProfile b L (logY b L n) ≠ 0 := by
    intro hz
    norm_num [hz] at hh
  rw [divider,inverseWeight,exp_logY _ _ hn,← mul_assoc,← mul_assoc,
    ← div_eq_mul_inv,div_eq_iff h',massProfile_logY _ _ hn]
  have hx := X_pos L
  have hy := Y_pos b L
  push_cast
  field_simp

end
end EHWindow
