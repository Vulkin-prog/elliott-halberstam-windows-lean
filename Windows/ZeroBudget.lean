module

public import Windows.LocalCount
public import Windows.Growth
import Windows.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

/-! # A uniform estimate for the closed window -/

open Complex (I)
variable {b t : ℝ} {q L : ℕ} {χ : DC q} {ρ : ℂ}

theorem count_uniform (b : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ (χ : DC q), χ.IsPrimitive → ∀ t : ℝ, |t| ≤ X L / 2 →
        (count b t χ : ℝ) ≤ C*L := by
  obtain ⟨A,hA,h⟩ := count_selected
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * T b + 1)
  let C := (n:ℝ) * (2*A) + 1
  refine ⟨C, by unfold C; nlinarith [Nat.cast_nonneg (α := ℝ) n],?_⟩
  filter_upwards [tends_X.eventually (eventually_ge_atTop (2*(|T b|+n+4)))] with L hL
  intro q _ hq χ hχ t ht
  have hf := finite_window hχ b t
  rw [count,finsum_mem_eq_finite_toFinset_sum _ hf,Nat.cast_sum]
  let u := t - T b - 1
  have hs : (hf.toFinset : Set ℂ) ⊆ band χ u (u+n) := by
    intro ρ hρ
    obtain ⟨hz,hu⟩ := hf.mem_toFinset.mp hρ
    obtain ⟨hl,hr⟩ := abs_le.mp hu
    unfold u
    exact ⟨hz,by linarith,by linarith⟩
  have hu : |u|+n+3 ≤ X L := by
    have hu := (abs_sub (t-T b) 1)
    rw [abs_one] at hu
    unfold u
    linarith [abs_sub t (T b)]
  have he : Real.log (q*(|u|+n+3)) ≤ L+(L:ℝ) := by
    have hq₀ : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    rw [Real.log_mul hq₀.ne' (by positivity)]
    exact add_le_add (log_le_L hq₀ hq) (log_le_L (by positivity) hu)
  refine (h χ hχ u n _ hs).trans ?_
  have hA₀ : 0 ≤ A := by linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hA₀)
    (Nat.cast_nonneg n)).trans ?_
  unfold C
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem F_line_norm (b : ℝ) (L : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    ‖F b L z‖ = (Real.exp (b/2) / |1+h b * Real.cosh (π*z.im)|)^L := by
  have hs : Complex.sin (π*z) = ↑(Real.cosh (π*z.im)) := by
    rw [Complex.sin_eq]
    simp [hz,show π * (2:ℝ)⁻¹ = π/2 by ring,Complex.sin_pi_div_two,Complex.cos_pi_div_two]
  rw [F,norm_pow,norm_div,Complex.norm_exp,hs]
  rw [show (1:ℂ)+h b * ↑(Real.cosh (π*z.im)) = ↑(1+h b * Real.cosh (π*z.im)) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs]
  have he : ((b:ℂ) * (1-z)).re = b/2 := by simp [hz]; ring
  rw [he]

theorem F_line_le (hb : Admissible b) (L : ℕ) {z : ℂ} (hz : z.re = 1/2) :
    ‖F b L z‖ ≤ 1 := by
  rw [F_line_norm b L hz]
  apply pow_le_one₀ (by positivity)
  have he := mul_le_mul_of_nonneg_left (Real.one_le_cosh (π*z.im)) hb.h_pos.le
  have hd : Real.exp (b/2) ≤ |1+h b * Real.cosh (π*z.im)| := by
    apply le_trans _ (le_abs_self _)
    unfold h at he ⊢
    linarith
  exact (div_le_one (lt_of_lt_of_le (Real.exp_pos _) hd)).mpr hd

theorem kernel_le (hb : Admissible b) (L : ℕ) (t : ℝ) (hz : ρ.re = 1/2) :
    ‖kernel b L t ρ‖ ≤ 1 := by
  rw [kernel,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (X_pos _),
    show (ρ-1/2).re = 0 by simp [hz], Real.rpow_zero,one_mul]
  exact F_line_le hb L (by simp [hz])

theorem Z_le_count (hb : Admissible b) (L : ℕ) (t : ℝ) [NeZero q] (hχ : χ.IsPrimitive) :
    ‖Z b L t χ‖ ≤ count b t χ := by
  have hf := finite_window hχ b t
  rw [Z,count,finsum_mem_eq_finite_toFinset_sum _ hf,finsum_mem_eq_finite_toFinset_sum _ hf,
    Nat.cast_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => ?_)
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (kernel_le hb _ _
    (on_line (hf.mem_toFinset.mp hρ).1))

theorem Z_uniform (hb : Admissible b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X L →
      ∀ χ ∈ prim q, ∀ t : ℝ, |t| ≤ X L / 2 → ‖Z b L t χ‖ ≤ C*L := by
  obtain ⟨C,hC,h⟩ := count_uniform b
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with L hL
  intro q _ hq χ hχ t ht
  exact (Z_le_count hb L t (mem_prim.mp hχ)).trans (hL hq χ (mem_prim.mp hχ) t ht)

theorem height_room (B : ℝ) : ∀ᶠ L : ℕ in atTop, (L:ℝ)^B ≤ X L / 2 := by
  filter_upwards [le_Xpow (by norm_num : (0:ℝ)<1) 2 B] with L hL
  rw [Real.rpow_one] at hL
  linarith

end
end EHWindow
