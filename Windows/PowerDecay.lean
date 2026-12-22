module

public import Windows.Vertical
public import Windows.Growth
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

/-! # Uniform integrable majorants for rescaled high powers

Divide n factors into m fixed blocks and use Bernoulli's inequality on
each block. This works for n = L and n = L − 1. -/

def width (L : ℕ) := Real.sqrt L
theorem width_pos {L : ℕ} (hL : 0 < L) : 0 < width L :=
  Real.sqrt_pos.mpr (by exact_mod_cast hL)
theorem width_nn (L : ℕ) : 0 ≤ width L := Real.sqrt_nonneg _
@[simp] theorem width_sq (L : ℕ) : width L ^ 2 = L := Real.sq_sqrt (by positivity)
@[simp] theorem width_mul (L : ℕ) : width L * width L = L := by rw [← sq,width_sq]

theorem width_tends : Tendsto width atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem inv_width_tends : Tendsto (fun L => (width L)⁻¹) atTop (𝓝 0) :=
  width_tends.inv_tendsto_atTop

theorem div_width_sq (z : ℝ) (L : ℕ) : (z/width L)^2 = z^2/L := by
  rw [div_pow,width_sq]

variable {m n L : ℕ} {a K M : ℝ}

theorem blocks_size (hm : 0 < m) (hmn : m ≤ n) (hn : L ≤ n+1) :
    L ≤ 2*m*(n/m) := by
  have hd := Nat.div_add_mod n m
  have hr := Nat.mod_lt n hm
  have hg : m ≤ m*(n/m) := Nat.le_mul_of_pos_right _ (Nat.div_pos hmn hm)
  rw [mul_assoc]
  omega

theorem blocks_envelope (ha : 0 < a) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L n : ℕ}, 0 < L → m ≤ n → L ≤ n+1 →
    ∀ z : ℝ, ((1+|z|)^m)^2 ≤ C * (1+a*(z/width L)^2)^n := by
  let c := 2+4*(m:ℝ)/a
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c^m,by positivity,?_⟩
  intro L n hL hmn hn z
  have hl : 0 < (L:ℝ) := by positivity
  have hh : (L:ℝ) ≤ 2*(m:ℝ)*(↑(n/m) : ℝ) := by exact_mod_cast blocks_size hm hmn hn
  have hu : 2*z^2 ≤ (4*(m:ℝ)/a)*((n/m:ℕ) * (a*(z/width L)^2)) := by
    rw [div_width_sq]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg z)]
  have he : (1+|z|)^2 ≤ c * (1 + a*(z/width L)^2)^(n/m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (a := a*(z/width L)^2)
      (by have := mul_nonneg ha.le (sq_nonneg (z/width L)); linarith) (n/m)) hc.le)
    have h' : 0 ≤ (↑(n/m) : ℝ) * (a*(z/width L)^2) := by positivity
    have hc' : 0 ≤ 4*(m:ℝ)/a := by positivity
    unfold c
    nlinarith [sq_abs z,sq_nonneg (|z|-1)]
  rw [← pow_mul,mul_comm m 2,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he m).trans ?_
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right
    (by positivity)) (Nat.div_mul_le_self n m)) (by positivity)

/-- A polynomial of any fixed degree can be carried through the integral. -/
theorem power_majorant (ha : 0 < a) (hK : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ {n : ℕ}, L ≤ n+1 → n ≤ L →
      ∀ z V : ℝ, 0 ≤ V → V^2 * (1+a*(z/width L)^2) ≤ Real.exp (K/L) →
        (1+|z|)^k * V^n ≤ C * (1+z^2)⁻¹ := by
  obtain ⟨C,hC,h⟩ := blocks_envelope ha (show 0 < k+2 by omega)
  refine ⟨Real.sqrt (C * Real.exp K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (k+3)] with L hL
  intro n hn hn' z V hV hv
  have hl : 0 < L := by omega
  have he := h hl (by omega : k+2 ≤ n) hn z
  have hpow : (V^2 * (1+a*(z/width L)^2))^n ≤ Real.exp K := by
    refine (pow_le_pow_left₀ (by positivity) hv n).trans ?_
    rw [← Real.exp_natCast_mul,Real.exp_le_exp]
    have hn' : (n:ℝ) ≤ L := by exact_mod_cast hn'
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hn' hK
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hq : (1+|z|)^k * V^n * (1+z^2) ≤ (1+|z|)^(k+2) * V^n := by
    rw [pow_add,mul_right_comm _ (V^n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_abs z,abs_nonneg z])
      (by positivity)) (by positivity)
  refine hq.trans (le_of_sq_le_sq ?_ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (by positivity), mul_pow,← pow_mul V,mul_comm n 2,pow_mul V]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_pow] at hpow
  rw [mul_assoc,mul_comm ((1+a*(z/width L)^2)^n)]
  exact mul_le_mul_of_nonneg_left hpow hC.le

theorem power_difference {R : ℝ} {a c : ℂ} (ha : ‖a‖ ≤ R) (hc : ‖c‖ ≤ R) (n : ℕ) :
    ‖a^(n+1)-c^(n+1)‖ ≤ (n+1:ℝ) * ‖a-c‖ * R^n := by
  have hR := (norm_nonneg _).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1+1)-c^(n+1+1)=a*(a^(n+1)-c^(n+1))+(a-c)*c^(n+1) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul ha ih (norm_nonneg _) hR)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hc _) (norm_nonneg _))).trans_eq ?_
    push_cast
    ring

end
end EHWindow
