module

public import Windows.ZeroApprox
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

/-! # The mixed covariance in Theorem 2.2 -/

def predicted (b : ℝ) (L : ℕ) (t s : ℝ) :=
  3*(1-b)/(16*ztwo^2*Real.sqrt (π*ν b)) * Real.sqrt L *
    Real.exp (-(ν b)*L*(t-s)^2/4)

def average (U : ℝ) (F G : Family) := corr U F G / (↑(U^2):ℂ)

theorem predicted_eq (b : ℝ) (L : ℕ) (t s : ℝ) :
    predicted b L t s = density * curve b L t s := by
  unfold predicted density curve width
  ring

theorem corr_neg (U : ℝ) (F G : Family) : corr U (-F) (-G) = corr U F G := by
  simp only [corr,Pi.neg_apply,map_neg,neg_mul_neg]

theorem normalized (hU : 0 < U)
    (h : ‖corr U F G - (↑(density*U^2*a):ℂ)‖ ≤ C*U^2) :
    ‖average U F G - (↑(density*a):ℂ)‖ ≤ C := by
  have hh : (↑(U^2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [average,div_sub' hh,← Complex.ofReal_mul,
    show U^2*(density*a) = density*U^2*a by ring,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg U),div_le_iff₀ (by positivity)]
  exact h

theorem covariance (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ,
      |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖average (Q b L) (rotated b L t) (rotated b L s) - (predicted b L t s:ℂ)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨2*C+modelCost b,add_pos (by positivity) (modelCost_pos hb),fun B => ?_⟩
  filter_upwards [h B,full_correlation hb B,eventually_gt_atTop 0]
    with L he hL hp t s ht hs
  obtain ⟨h₁,_,h₂,_⟩ := he t ht
  obtain ⟨h₃,h₄,_,_⟩ := he s hs
  have hh := corr_error (width_pos hp) hC.le h₁ h₄
  have hh' := corr_error (width_pos hp) hC.le h₃ h₂
  rw [corr_flip] at hh'
  rw [predicted_eq]
  apply normalized (Q_pos b L)
  rw [← corr_neg]
  refine (norm_approx (a:=C*Q b L^2+C*Q b L^2) ?_ (hL _ _ ht hs)).trans_eq (by ring)
  rw [Mix.corr_difference]
  exact (norm_add_le ..).trans (add_le_add hh hh')

theorem zero_short (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      ‖corr (Q b L) (negZ b L t) (shortTest b L t) -
        (↑(density*Q b L^2*(shortLead b*width L)):ℂ)‖ ≤ C * Q b L^2 := by
  obtain ⟨C,hC,h⟩ := energy_at hb
  refine ⟨C+modelCost b,add_pos hC (modelCost_pos hb),fun B => ?_⟩
  filter_upwards [h B,short_correlation hb,eventually_gt_atTop 0]
    with L he hL hp t ht
  obtain ⟨h₁,_,_,h₂⟩ := he t ht
  have hh := corr_error (width_pos hp) hC.le h₁ h₂
  rw [add_mul]
  refine norm_approx ?_ (hL t)
  simpa only [corr,Pi.sub_apply,sub_mul,sum_sub_distrib] using hh


end Mix

end
end EHWindow
