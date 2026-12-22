module

public import Direct.Explicit
public import Direct.Family
public import Direct.TwoNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open Complex (I)
open scoped ArithmeticFunction
open Sieve Mix
variable {b t a u x y U V σ A B C D : ℝ} {q n L j k : ℕ} {χ : DC q}
variable {S J : Finset ℕ} {F G : Family} {f : ℕ → ℂ}


/-! # Lemma 7.2 via the multiplicative large sieve

A close comparison with finite Dirichlet polynomials on the primitive
characters of conductor greater than one is sufficient. -/

theorem piece_estimate (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {U : ℝ}, 0 < U →
      ∀ {S : Finset ℕ}, (∀ q ∈ S, U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U) → ∀ j : ℕ,
        Real.sqrt (measure S (poly (piece L j) (exactCoeff b L t))) ≤
          Real.sqrt (U+X L/U)*(C*L*charge b L j) := by
  obtain ⟨C,hC,h⟩ := piece_cost hb
  refine ⟨6*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L he hL t U hU S hS j
  have hx := X_pos L
  have h₀ := charge_nn b hL j
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  apply le_of_mul_le_mul_left _ hU
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ U+X L/U),← mul_assoc,mul_add,
    mul_div_cancel₀ _ hU.ne']
  refine (weighted_sieve (J:=piece L j) hU hS (roof_one j)
    (fun _ hn => (piece_bounds hn).1) (exactCoeff b L t)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (he t j).1 (sq_nonneg U)
  have h₂ := (he t j).2
  linarith [mul_nonneg hx.le (sq_nonneg (C*L*charge b L j)),
    mul_nonneg (sq_nonneg U) (sq_nonneg (C*L*charge b L j))]

theorem cut_measure (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, ∀ {U : ℝ}, 0 < U →
      ∀ {S : Finset ℕ}, (∀ q ∈ S, U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U) →
        measure S (cutPoly b L t) ≤ C*((U+X L/U)*(L:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := piece_estimate hb
  refine ⟨(8*C)^2,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with L he hL t U hU S hS
  have hx := X_pos L
  have h₀ : 0 ≤ U + X L/U := by positivity
  have hh : Real.sqrt (measure S (cutPoly b L t)) ≤ Real.sqrt (U + X L/U) * (C*L*8) := by
    rw [cutPoly,all_pieces]
    refine (measure_sum ..).trans ((sum_le_sum (fun j _ => he t hU hS j)).trans ?_)
    rw [← mul_sum,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (charge_sum hb hL) (by positivity)) (by positivity)
  have hd := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (measure_nn ..),mul_pow,Real.sq_sqrt h₀] at hd
  exact hd.trans_eq (by ring)

theorem cut_error (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ q ∈ moduli (Q b L), q ≠ 1 →
      ∀ χ ∈ prim q, ‖(negZ b L t - cutPoly b L t) q χ‖ ≤ 1/(L:ℝ) := by
  filter_upwards [cutPoly_saving hb B,lemma_6_1 hb B,twist_tail hb] with L hs he ht t h q hq hq₁ χ hχ
  have : NeZero q := moduli_nz hq
  have hh := he (mem_moduli.mp hq).2 (mem_prim.mp hχ) t h
  rw [ite_eq_right hq₁,zero_sub,← neg_mul] at hh
  have h₀ := ht t χ
  rw [norm_sub_rev] at h₀
  rw [Pi.sub_apply,Pi.sub_apply,cutPoly_norm]
  exact (div_le_div_of_nonneg_right (norm_approx h₀ hh) (root_pos L).le).trans hs

theorem measure_error (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ U : ℝ, 1 ≤ U →
      measure (dyadic b L U) (negZ b L t - cutPoly b L t) ≤ 2*U := by
  filter_upwards [cut_error hb B,eventually_real 1] with L he hL t ht U hU
  have h₀ : 0 < U := by linarith
  have hs : dyadic b L U ⊆ moduli (min (2*U) (Q b L)) := filter_subset ..
  refine (moduli_sum_le (by positivity : 0 ≤ 2*U) (hs.trans (moduli_mono (min_le_left ..)))
    zero_le_one ?_).trans_eq (mul_one _)
  intro q hq
  have : NeZero q := moduli_nz (hs hq)
  have hq₁ : q ≠ 1 := by
    have hh := (mem_filter.mp hq).2
    intro e
    rw [e,Nat.cast_one] at hh
    linarith
  have h := he t ht q (moduli_mono (min_le_right ..) (hs hq)) hq₁
  rw [div_le_iff₀ φ_pos,one_mul]
  refine (sum_le_sum (fun χ hχ => pow_le_pow_left₀ (norm_nonneg _)
    ((h χ hχ).trans (div_le_one_of_le₀ hL (by linarith))) 2)).trans ?_
  rw [one_pow,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr card_prim_le

theorem dyadic_second_moment (hb : Admissible b) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ∀ U : ℝ, 1 ≤ U → U ≤ Q b L →
        ∑ q ∈ dyadic b L U, V2 b L t q / φ q ≤ C * ((U + X L / U) * (L:ℝ)^2) := by
  obtain ⟨C,hC,h⟩ := cut_measure hb
  refine ⟨2*(2+C),by positivity,?_⟩
  filter_upwards [h,measure_error hb B,eventually_real 1] with L he hh hL t ht U hU _
  have hx := X_pos L
  have hu : 0 < U := by linarith
  have hs (q : ℕ) (hq : q ∈ dyadic b L U) : U < (q:ℝ) ∧ (q:ℝ) ≤ 2*U := by
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    exact ⟨h',(mem_moduli.mp h).2.trans (min_le_left ..)⟩
  have hd := measure_add (dyadic b L U) (negZ b L t - cutPoly b L t) (cutPoly b L t)
  rw [sub_add_cancel] at hd
  have ha : U ≤ (U+X L/U)*(L:ℝ)^2 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ X L/U)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL))
  have hz : measure (dyadic b L U) (negZ b L t) ≤ _ :=
    hd.trans (mul_le_mul_of_nonneg_left (add_le_add (hh t ht U hU) (he t hu hs)) (by norm_num))
  rw [show (∑ q ∈ dyadic b L U, V2 b L t q / φ q) = measure (dyadic b L U) (negZ b L t)
    by simp only [measure,V2,negZ_norm]]
  linarith


end
end EHWindow.Direct
