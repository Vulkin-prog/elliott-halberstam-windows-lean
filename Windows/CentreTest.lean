module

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


/-! # Removing the main term by the case of conductor one -/

@[simp] theorem moduli_one : moduli 1 = {1} := by simp [moduli]

theorem Pmax_uniform (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ q ∈ moduli (X L), Pmax b L t q ≤ φ q * (L:ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := Z_uniform hb
  filter_upwards [h,height_room B,eventually_real C] with L he hh hL t ht q hq
  have := moduli_nz hq
  refine maxNorm_le.mpr fun a => (norm_sum_le _ _).trans ?_
  have h' (χ : DC q) (hχ : χ ∈ prim q) :
      ‖phased b L t a χ‖ ≤ (L:ℝ)^2 := by
    rw [phased_norm]
    exact (he (mem_moduli.mp hq).2 χ hχ t (ht.trans hh)).trans (by nlinarith)
  refine (sum_le_sum h').trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_prim_le) (by positivity)

theorem weighted_one (hb : Admissible b) : Saves X (fun L t => Dmax b L t 1) := by
  suffices hh : Weighted b (fun _ => 1) by
    simpa only [Weighted,Saves,Dsum,moduli_one,sum_singleton] using hh
  apply (weighted_iff_primitive hb ((tends_Q hb).eventually (eventually_ge_atTop 1))).mpr
  intro A B _
  filter_upwards [Pmax_uniform hb B,X_saving (by norm_num : (0:ℝ) < 1/2) 1 2 A,
    eventually_gt_atTop 0] with L h hL hp t ht
  simp only [moduli_one,sum_singleton,φ_one,div_one,root,Real.sqrt_eq_rpow]
  have he := h t (grid_bound hp ht) 1 (mem_moduli.mpr ⟨one_pos,by simpa using X_one L⟩)
  rw [φ_one,one_mul] at he
  rw [one_mul,Real.rpow_two] at hL
  exact he.trans hL

theorem save_constant : Saves X (fun _ _ => 1) := by
  intro A B _
  filter_upwards [X_saving (by norm_num : (0:ℝ)<1) 1 0 A] with L hl t _
  simpa only [Real.rpow_zero,Real.rpow_one,one_mul] using hl

theorem save_range (hb : Admissible b) : Saves X (fun L _ => Q b L) := by
  intro A B _
  filter_upwards [R_saving hb 1 0 A] with L hl t _
  exact (Q_le_R b L).trans (by simpa using hl)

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
end EHWindow
