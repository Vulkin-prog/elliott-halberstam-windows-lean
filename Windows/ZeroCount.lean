module

public import Windows.LargeValues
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

/-! # A positive proportion, at every height in the range -/

def tall (b : ℝ) (L : ℕ) (t a : ℝ) (q : ℕ) :=
  (prim q).filter fun χ => a*(L:ℝ)^(1/4:ℝ) ≤ ‖Z b L t χ‖

def tallCount (b : ℝ) (L : ℕ) (t a : ℝ) :=
  ∑ q ∈ Sieve.band (Q b L), ((tall b L t a q).card : ℝ)

theorem quarter (L : ℕ) : √(width L) = (L:ℝ)^(1/4:ℝ) := by
  rw [width,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

theorem tall_count (b : ℝ) (L : ℕ) (t a : ℝ) :
    tallCount b L t a = ((above (Q b L) (negZ b L t) (a*√(width L))).card : ℝ) := by
  have hh : above (Q b L) (negZ b L t) (a*√(width L)) =
      (Sieve.band (Q b L)).sigma (tall b L t a) := by
    ext i
    simp only [above,tall,points,valAt,mem_filter,mem_sigma,negZ_norm,quarter,and_assoc]
  rw [hh,card_sigma,Nat.cast_sum,tallCount]

theorem short_lower (hb : Admissible b) :
    ∃ w : ℝ, 0 < w ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      2*w*Q b L^2*width L ≤ ‖corr (Q b L) (negZ b L t) (shortTest b L t)‖ := by
  obtain ⟨C,hC,h⟩ := zero_short hb
  have hh := shortLead_pos hb
  have hd := density_pos
  refine ⟨density*shortLead b/4,by positivity,fun B => ?_⟩
  filter_upwards [h B,width_tends.eventually
    (eventually_ge_atTop (2*C/(density*shortLead b)))] with L hL hw t ht
  rw [div_le_iff₀ (by positivity)] at hw
  have h₁ := hL t ht
  rw [norm_sub_rev] at h₁
  have h₂ := (norm_le_norm_sub_add _ _).trans (add_le_add h₁ le_rfl)
  have := width_nn L
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h₂
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (Q b L))]

theorem positive_proportion (hb : Admissible b) :
    ∃ a : ℝ, 0 < a ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      a*Q b L^2 ≤ tallCount b L t a := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  obtain ⟨w,hw,h'⟩ := short_lower hb
  let D := 64*coefficientCost b^2
  have hd : 0 < D := by have := coefficientCost_pos hb; unfold D; positivity
  let a := min (w/√C) (w^4/(C^2*D))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨a,ha,fun B => ?_⟩
  filter_upwards [h B,h' B,short_fourth hb,eventually_gt_atTop 0]
    with L he hm h₄ hp t ht
  rw [tall_count]
  exact large_values (Q_pos b L) (width_pos hp) hC hd hw (he t ht).zero (he t ht).part
    (h₄ t) (hm t ht) ha (min_le_left ..) (min_le_right ..)


end Mix

end
end EHWindow
