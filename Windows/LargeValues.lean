module

public import Windows.ShortFourth
public import Windows.Covariance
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

/-! # A mixed-moment lower bound for the number of large values

We split directly at the desired threshold and apply Cauchy's
inequality twice on the upper part. -/

def above (U : ℝ) (F : Family) (Y : ℝ) :=
  (points U).filter fun i => Y ≤ ‖valAt F i‖

def absolute (T : Finset Point) (F G : Family) :=
  ∑ i ∈ T, ‖valAt F i‖*‖valAt G i‖

theorem absolute_nn (T : Finset Point) (F G : Family) : 0 ≤ absolute T F G :=
  sum_nonneg fun _ _ => by positivity

theorem absolute_bound {T : Finset Point} (ht : T ⊆ points U) (F G : Family) :
    absolute T F G ^ 4 ≤ energy U F ^ 2 * (T.card * fourth U G) := by
  let a := fun i => ‖valAt F i‖
  let b := fun i => ‖valAt G i‖
  have he : (∑ i ∈ T, a i^2) ≤ energy U F := by
    rw [← points_energy]
    exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)
  have hh : (∑ i ∈ T, b i^2)^2 ≤ T.card * fourth U G := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => b i^2)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ht
      (fun _ _ _ => by positivity)) (Nat.cast_nonneg _))
  have h := (sum_mul_sq_le_sq_mul_sq T a b).trans
    (mul_le_mul_of_nonneg_right he (sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [show absolute T F G^4 = (absolute T F G^2)^2 by ring]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem one_norm (hu : 0 ≤ U) (hv : 0 ≤ V) (hc : 0 ≤ C)
    (hg : energy U G ≤ C*U^2*V) :
    ∑ i ∈ points U, ‖valAt G i‖ ≤ √C*U^2*√V := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq (points U) (fun _ => (1:ℝ))
    (fun i => ‖valAt G i‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,points_energy,points_card] at h
  refine h.trans ((mul_le_mul (pop_upper hu) hg (energy_nn ..) (sq_nonneg _)).trans_eq ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hv]
  ring

theorem corr_split (hu : 0 ≤ U) (hv : 0 ≤ V) (hc : 0 ≤ C)
    (hg : energy U G ≤ C*U^2*V) (F : Family) (ha : 0 ≤ a) :
    ‖corr U F G‖ ≤ a*√C*U^2*V + absolute (above U F (a*√V)) F G := by
  let T := above U F (a*√V)
  have ht : T ⊆ points U := filter_subset ..
  have he : ‖corr U F G‖ ≤ absolute (points U) F G := by
    rw [← points_corr]
    exact (norm_sum_le ..).trans_eq (sum_congr rfl fun _ _ => by rw [norm_mul,Complex.norm_conj])
  refine he.trans ?_
  unfold absolute
  rw [← sum_sdiff ht]
  apply add_le_add_left
  refine le_trans (b:=∑ i ∈ points U \ T, (a*√V)*‖valAt G i‖) ?_ ?_
  · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact le_of_not_ge fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [← mul_sum]
  have h := (sum_le_sum_of_subset_of_nonneg (show points U \ T ⊆ points U from sdiff_subset)
    (fun _ _ _ => norm_nonneg _)).trans (one_norm hu hv hc hg)
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  calc
    _ = a*√C*U^2*(√V)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hv]


theorem large_values (hu : 0 < U) (hv : 0 < V) (hc : 0 < C) (hd : 0 < D) (hw : 0 < w)
    (hf : energy U F ≤ C*U^2*V) (hg : energy U G ≤ C*U^2*V)
    (hg' : fourth U G ≤ D*U^2*V^2) (hm : 2*w*U^2*V ≤ ‖corr U F G‖)
    (ha : 0 < a) (ha₁ : a ≤ w/√C) (ha₂ : a ≤ w^4/(C^2*D)) :
    a * U^2 ≤ ((above U F (a*√V)).card : ℝ) := by
  let T := above U F (a*√V)
  have he : a*√C*U^2*V ≤ w*U^2*V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (by positivity)).mp ha₁) (sq_nonneg _)) hv.le
  have hh : w*U^2*V ≤ absolute T F G := by
    have h := corr_split hu.le hv.le hc.le hg F ha.le
    unfold T
    linarith
  have h₁ := (pow_le_pow_left₀ (by positivity) hh 4).trans
    (absolute_bound (show T ⊆ points U from filter_subset ..) F G)
  have h₂ := h₁.trans (mul_le_mul (pow_le_pow_left₀ (energy_nn ..) hf 2)
    (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)) (by positivity))
  apply (mul_le_mul_of_nonneg_right ha₂ (sq_nonneg U)).trans
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < C^2*D * U^6*V^4 by positivity)
  change _ ≤ (T.card:ℝ)*_
  calc
    _ = (w*U^2*V)^4 := by field_simp
    _ ≤ _ := h₂.trans_eq (by ring)

end Mix

end
end EHWindow
