module

public import Windows.BandSieve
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

/-! # Finite energy inequalities on the character side -/

theorem sq_norm_sum {ι : Type*} (T : Finset ι) (h : ι → ℂ) :
    ‖∑ j ∈ T, h j‖^2 ≤ T.card * ∑ j ∈ T, ‖h j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun j => ‖h j‖)

theorem corr_cauchy (U : ℝ) (F G : Family) :
    ‖corr U F G‖^2 ≤ energy U F * energy U G := by
  rw [← points_corr,← points_energy,← points_energy]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq ..

theorem family_sum {ι : Type*} (T : Finset ι) (H : ι → Family) (q : ℕ) (χ : DC q) :
    (∑ j ∈ T, H j) q χ = ∑ j ∈ T, H j q χ := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih => rw [sum_insert hj,sum_insert hj,Pi.add_apply,Pi.add_apply,ih]

theorem energy_sum {ι : Type*} (T : Finset ι) (H : ι → Family)
    (h : ∀ j ∈ T, energy U (H j) ≤ C) :
    energy U (∑ j ∈ T, H j) ≤ (T.card:ℝ)^2*C := by
  rw [← points_energy]
  simp only [valAt,family_sum]
  refine (sum_le_sum (fun i _ => sq_norm_sum T (fun j => H j i.1 i.2))).trans ?_
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j hj => (points_energy _ _).trans_le (h _ hj)

theorem energy_uniform (hu : 0 ≤ U) (h : ∀ q ∈ Sieve.band U, ∀ χ ∈ prim q, ‖F q χ‖ ≤ C) :
    energy U F ≤ U^2*C^2 := by
  rw [← points_energy]
  refine (sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _)
    (h _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hi).2) 2)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((points_card U).trans_le (pop_upper hu)) (sq_nonneg _)

theorem energy_approx (U : ℝ) (F G H : Family) :
    energy U (F-H) ≤ 2*(energy U (F-G)+energy U (G-H)) := by
  rw [← points_energy,← points_energy,← points_energy,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [valAt,Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    _ (G i.1 i.2) _) 2).trans ?_
  nlinarith [sq_nonneg (‖F i.1 i.2-G i.1 i.2‖ - ‖G i.1 i.2-H i.1 i.2‖)]

theorem corr_difference (U : ℝ) (F G H K : Family) :
    corr U F G - corr U H K = corr U (F-H) G + corr U H (G-K) := by
  simp only [corr,Pi.sub_apply,map_sub,sub_mul,mul_sub,sum_sub_distrib]
  ring

theorem poly_sdiff (hs : S ⊆ T) (f : ℕ → ℂ) :
    poly T f - poly S f = poly (T \ S) f := by
  funext q χ
  exact (sum_sdiff_eq_sub hs).symm


end Mix

end
end EHWindow
