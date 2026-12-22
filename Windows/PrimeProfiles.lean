module

public import Windows.AverageDiagonal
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

/-! # The two tests averaged over primitive characters -/

def full (b : ℝ) (L : ℕ) (t : ℝ) := poly (core b L) (gCoeff b L t)
def shortTest (b : ℝ) (L : ℕ) (t : ℝ) := poly (brief b L) (gCoeff b L t)

def modelCost (b : ℝ) := sieveCost b + density*covCost b

theorem modelCost_pos (hb : Admissible b) : 0 < modelCost b :=
  add_pos (sieveCost_pos hb) (mul_pos density_pos (covCost_pos hb))

theorem lift_inner (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ∀ a : ℝ, ‖innerPrime (core b L) f g - (a:ℂ)‖ ≤ covCost b →
        ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
          (↑(density*Q b L^2*a):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [mixed_sieve hb] with L h f g hf hg a ha
  have he := mul_nonneg density_pos.le (sq_nonneg (Q b L))
  refine (norm_approx (h _ _ hf hg) (c:=density*Q b L^2*covCost b) ?_).trans_eq ?_
  · rw [Complex.ofReal_mul (density*Q b L^2) a,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left ha he
  · unfold modelCost
    ring

theorem full_correlation (hb : Admissible b) (B : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t s : ℝ, |t| ≤ (L:ℝ)^B → |s| ≤ (L:ℝ)^B →
      ‖corr (Q b L) (full b L t) (full b L s) -
        (↑(density*Q b L^2*curve b L t s):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [lift_inner hb,prime_covariance hb B] with L h h' t s ht hs
  exact h _ _ (g_controlled hb L t) (g_controlled hb L s) _ (h' _ _ ht hs)

theorem inner_mask (hs : S ⊆ T) (f g : ℕ → ℂ) :
    innerPrime T f (mask S g) = innerPrime S f g :=
  mask_sum hs (fun n z => f n * conj z) (fun _ => by simp) g

theorem short_correlation (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      ‖corr (Q b L) (full b L t) (shortTest b L t) -
        (↑(density*Q b L^2*(shortLead b*width L)):ℂ)‖ ≤ modelCost b * Q b L^2 := by
  filter_upwards [lift_inner hb,prime_short hb,brief_core b] with L h h' hh t
  rw [shortTest,← poly_mask hh]
  exact h _ _ (g_controlled hb L t) ((g_controlled hb L t).masked _) _
    (by rw [inner_mask hh]; exact h' t)

def polyCost (b : ℝ) := sieveCost b + density*coefficientCost b

theorem polyCost_pos (hb : Admissible b) : 0 < polyCost b :=
  add_pos (sieveCost_pos hb) (mul_pos density_pos (coefficientCost_pos hb))

theorem poly_energy (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ S ⊆ core b L, ∀ t : ℝ,
      energy (Q b L) (poly S (gCoeff b L t)) ≤ polyCost b * Q b L ^ 2 * width L := by
  filter_upwards [mixed_sieve hb,envelope_sum hb,eventually_gt_atTop 0]
    with L h h₁ hL S hs t
  let f := mask S (gCoeff b L t)
  have hc : Controlled b L f := (g_controlled hb L t).masked S
  have he := h f f hc hc
  have hm : innerPrime (core b L) f f = ↑(mass (core b L) f) := by
    simp only [innerPrime,mass,Complex.ofReal_sum,norm_sq_complex]
  rw [← energy_eq,hm,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    at he
  have hu := mul_le_mul_of_nonneg_left (hc.mass hb h₁ (Subset.refl _))
    (mul_nonneg density_pos.le (sq_nonneg (Q b L)))
  have hh := le_mul_of_one_le_right (mul_nonneg (sieveCost_pos hb).le (sq_nonneg (Q b L)))
    (one_le_width hL)
  rw [← poly_mask hs]
  change energy _ (poly _ f) ≤ _
  unfold polyCost
  linarith [(abs_le.mp he).2]


end Mix

end
end EHWindow
