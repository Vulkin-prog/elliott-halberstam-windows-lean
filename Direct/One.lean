module

public import Direct.ZeroFree
public import Windows.CentreTest
public import Windows.Bulk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # Removing the conductor-one term with the classical zero-free region -/

theorem test_gap (hb : Admissible b) {ρ : ℂ} (t : ℝ)
    (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) (hg : 2 * gap L ≤ (1-ρ.re) * (L:ℝ)) :
    root L * ‖kernel b L t ρ‖ ≤ X L * Real.exp (-gap L) := by
  have he : (ρ-t*Complex.I).re = ρ.re := by simp
  have hd := den_core hb (h₀.le.trans he.ge) (he.le.trans h₁.le)
  rw [← abs_of_pos (root_pos L),← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,
      ← test_kernel,norm_test,F_base,norm_pow,norm_base,he,X,← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_self (Real.exp_pos _).le hd) L) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp]
  have h := mul_nonneg (by linarith [hb.2] : 0 ≤ 1/2-b)
    (mul_nonneg (by linarith : 0 ≤ 1-ρ.re) (Nat.cast_nonneg (α:=ℝ) L))
  linarith

theorem Z_one (hb : Admissible b) (A B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ χ ∈ prim 1, root L * ‖Z b L t χ‖ ≤ X L * (L:ℝ)^(-A) := by
  obtain ⟨C,hC,h⟩ := count_uniform b
  filter_upwards [h,zeta_gap b B,height_room B,gap_saving (A+2),eventually_real C]
    with L hc hg hh hs hL t ht χ hχ
  have hp := mem_prim.mp hχ
  have he := hc (by simpa using X_one L : ((1:ℕ):ℝ) ≤ X L) χ hp t (ht.trans hh)
  have hf := finite_window hp b t
  have hx := X_pos L
  rw [Z,finsum_mem_eq_finite_toFinset_sum _ hf]
  rw [count,finsum_mem_eq_finite_toFinset_sum _ hf,Nat.cast_sum] at he
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (root_pos _).le).trans ?_
  rw [mul_sum]
  have ha (ρ : ℂ) (hρ : ρ ∈ hf.toFinset) :
      root L * ‖(mult χ ρ : ℂ)*kernel b L t ρ‖ ≤
        X L * (L:ℝ)^(-(A+2)) * (mult χ ρ : ℝ) := by
    have hz := hf.mem_toFinset.mp hρ
    rw [norm_mul,Complex.norm_natCast,mul_comm (mult χ ρ:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((test_gap hb t hz.1.2.1 hz.1.2.2 (hg t ht χ ρ hz)).trans
      (mul_le_mul_of_nonneg_left hs hx.le)) (Nat.cast_nonneg _)
  apply (sum_le_sum ha).trans
  rw [← mul_sum]
  exact power_absorb hx.le (by linarith) le_rfl (sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    (he.trans (by rw [Real.rpow_two]; nlinarith))

theorem weighted_one (hb : Admissible b) : Saves X (fun L t => Dmax b L t 1) := by
  suffices hh : Weighted b (fun _ => 1) by
    simpa only [Weighted,Saves,Dsum,moduli_one,sum_singleton] using hh
  apply (weighted_iff_primitive hb ((tends_Q hb).eventually (eventually_ge_atTop 1))).mpr
  apply root_saves.mp
  intro A B _
  filter_upwards [Z_one hb A B,eventually_gt_atTop 0] with L he hL t ht
  simp only [moduli_one,sum_singleton,φ_one,div_one]
  rw [← le_div_iff₀' (root_pos L)]
  refine maxNorm_le.mpr fun a => (norm_sum_le _ _).trans ?_
  have hx := X_pos L
  have hr := root_pos L
  refine (sum_le_sum (fun χ hχ => ?_ : ∀ χ ∈ prim 1, ‖phased b L t a χ‖ ≤
    X L * (L:ℝ)^(-A) / root L)).trans ?_
  · rw [phased_norm,le_div_iff₀' hr]
    exact he t (grid_bound hL ht) χ hχ
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (Nat.cast_le_one.mpr
      (card_prim_le.trans (by norm_num)))

theorem weighted_iff_discrete (hb : Admissible b) {V : ℕ → ℝ}
    (hv : ∀ᶠ L in atTop, V L ≤ Q b L) :
    Weighted b V ↔ DiscreteTest b V := by
  apply close_saves (fun L => (X_pos L).le)
  have hx := Eventually.of_forall (fun L => (X_pos L).le) (f:=atTop)
  apply ((save_range hb).add ((save_constant.add (weighted_one hb) hx).poly 4) hx).mono
  intro B _
  filter_upwards [hv,discrete_close hb,eventually_real 2] with L hv' he hl t _
  have hs := moduli_mono (hv'.trans (Q_le_X hb _))
  rw [Dsum,discreteSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun q _ => he t q).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Real.rpow_ofNat]
  apply add_le_add (moduli_size (Q_pos b L).le (moduli_mono hv'))
  have hu := add_nonneg zero_le_one (Dmax_nn b L t 1)
  apply le_trans _ (mul_le_mul_of_nonneg_left (φ_sum_poly hl hs) hu)
  simp only [mul_sum,← mul_div_assoc,mul_one,le_refl]

end
end EHWindow.Direct
