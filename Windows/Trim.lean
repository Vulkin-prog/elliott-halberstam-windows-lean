module

public import Windows.MangoldtMass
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
open Complex (I)
open scoped ArithmeticFunction

namespace Mix

open Sieve
variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}
variable {f g : ℕ → ℂ} {F G : Family}

/-! # Trimming the Gaussian sequence and discarding proper prime powers -/

def middle (b : ℝ) (L : ℕ) := Ioc ⌊lo b L⌋₊ ⌊hi b L⌋₊

theorem mem_middle :
    n ∈ middle b L ↔ (n:ℝ) ∈ Set.Ioc (lo b L) (hi b L) := by
  rw [middle,mem_Ioc,Nat.floor_lt (lo_pos b L).le,Nat.le_floor_iff (hi_pos b L).le,Set.mem_Ioc]

theorem middle_buffer (hb : Admissible b) (L : ℕ) : middle b L ⊆ moduli (buffer L) := by
  intro n hn
  obtain ⟨hl,hu⟩ := mem_middle.mp hn
  exact mem_moduli.mpr ⟨Nat.cast_pos.mp ((lo_pos ..).trans hl),hu.trans (hi_le_buffer hb L)⟩

theorem core_middle (b : ℝ) (L : ℕ) : core b L ⊆ middle b L :=
  fun _ hn => mem_middle.mpr (mem_core.mp hn).2

theorem gaussian_mass (hb : Admissible b) (L n : ℕ) (t : ℝ) :
    ‖gaussianCoeff b L t n‖^2 = factor L n^2 * front b *
      Real.exp (-(2/ν b/2)*z b L n^2) := by
  rw [gaussianCoeff,norm_mul,cis_norm,mul_one,norm_mul,mul_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,bell_sq hb.ν_pos]
  unfold front
  ring

theorem remote (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ n : ℕ, 0 < n → n ∉ middle b L →
      Real.exp (-(2/ν b/2)*z b L n^2) ≤ 1/(L:ℝ)^2 := by
  have ha := hb.ν_pos
  filter_upwards [le_Xpow (by positivity : 0 < 2/ν b/2*0.0001^2) 1 (↑(2:ℕ)),
    eventually_gt_atTop 0] with L he hL n hn hn'
  rw [one_mul,Real.rpow_natCast,exp_scale] at he
  rw [mem_middle,in_window hL (Nat.cast_pos.mpr hn)] at hn'
  have hu := outside hn'
  have hl : 0.0001*width L ≤ |z b L n| := by linarith
  have hw := width_nn L
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,width_sq,sq_abs] at hs
  rw [neg_mul,Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) (he.trans ?_)
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem remote_mass (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      mass (moduli (buffer L) \ middle b L) (gaussianCoeff b L t) ≤ 4*front b/L := by
  filter_upwards [remote hb,eventually_gt_atTop 0] with L he hL t
  have hc := front_pos hb
  have hs := (sum_le_sum_of_subset_of_nonneg (sdiff_subset
    (s:=moduli (buffer L)) (t:=middle b L)) (f:=fun n => factor L n^2)
      (fun _ _ _ => sq_nonneg _)).trans (factor_mass hL)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ front b*(1/(L:ℝ)^2))).trans_eq (by field_simp))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [gaussian_mass hb,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (he n (mem_moduli.mp (mem_sdiff.mp hn).1).1 (mem_sdiff.mp hn).2) (by positivity)

theorem powers_sum (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∑ n ∈ middle b L \ core b L, Λ n ≤ 2*hi b L^(0.6:ℝ) := by
  filter_upwards [(hi_tends hb).eventually powers_bound] with L hL
  have he := (le_abs_self _).trans (hL _ ⟨hi_one hb L,le_rfl⟩)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime] at he
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans he
  intro n hn
  obtain ⟨hm,hc⟩ := mem_sdiff.mp hn
  have hu := mem_Ioc.mp hm
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu.2⟩,
    fun hp => hc (mem_core.mpr ⟨hp,mem_middle.mp hm⟩)⟩


theorem factor_core (hb : Admissible b) (hL : 0 < L) (hn : n ∈ middle b L) :
    factor L n ^ 2 ≤ Λ n * (2/lo b L) := by
  obtain ⟨hl,hu⟩ := mem_middle.mp hn
  have hp := lo_pos b L
  have hn' := hp.trans hl
  have hh : Λ n ≤ 2*L :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      ((Real.log_le_log hn' hu).trans (log_hi_le hb L))
  have hm := ArithmeticFunction.vonMangoldt_nonneg (n:=n)
  rw [factor_sq,div_mul_eq_div_div,sq,← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ hp hl.le
  rw [div_le_iff₀ (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hm

theorem powers_mass (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      mass (middle b L \ core b L) (gaussianCoeff b L t) ≤ front b/L := by
  filter_upwards [powers_sum hb,margin_one hb 4 1,eventually_gt_atTop 0]
    with L he h hL t
  have hh := lo_pos b L
  have hc := front_pos hb
  have ha := hb.ν_pos
  rw [Real.rpow_one] at h
  have hu : 2*hi b L^(0.6:ℝ)*(2/lo b L) ≤ 1/(L:ℝ) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hh (by positivity)]
    linarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2/lo b L)).trans hu)
      hc.le).trans_eq (by ring))
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [gaussian_mass hb]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))).trans
      (mul_le_mul_of_nonneg_right (factor_core hb hL (mem_sdiff.mp hn).1) hc.le)

theorem gaussian_poly (b : ℝ) (L : ℕ) (t : ℝ) :
    poly (core b L) (gaussianCoeff b L t) = poly (core b L) (gCoeff b L t) := by
  funext q χ
  exact sum_congr rfl fun p hp => by rw [gaussian_prime (mem_core.mp hp).1]

end Mix

end
end EHWindow
