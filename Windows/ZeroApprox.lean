module

public import Windows.BufferEnergy
public import Windows.Rotated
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

/-! # Mean square comparison with the full Gaussian sum -/

theorem approximation (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      energy (Q b L) (negZ b L t - full b L t) ≤ C*Q b L^2/L := by
  obtain ⟨C,hC,h⟩ := buffer_energy hb
  refine ⟨6+4*C,by positivity,fun B => ?_⟩
  filter_upwards [h,remote_energy hb,zero_energy hb B] with L hL he h₀ t ht
  let G := poly (moduli (buffer L)) (exactCoeff b L t)
  have hu : energy (Q b L) (cutPoly b L t - G) ≤ Q b L^2/L := by
    unfold G cutPoly
    rw [poly_sdiff (show moduli (buffer L) ⊆ cut L from moduli_mono (buffer_cut L))]
    exact he t
  have hh := (energy_approx _ _ G _).trans (mul_le_mul_of_nonneg_left
    (add_le_add hu (hL t)) zero_le_two)
  exact (energy_approx _ _ (cutPoly b L t) _).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (h₀ t ht) hh) zero_le_two).trans_eq (by ring))

structure EnergyAt (U W C : ℝ) (F G H : Family) : Prop where
  diff : energy U (F-G) ≤ C*U^2/W
  zero : energy U F ≤ C*U^2*W
  whole : energy U G ≤ C*U^2*W
  part : energy U H ≤ C*U^2*W

theorem energy_at (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B →
      EnergyAt (Q b L) (width L) C (negZ b L t) (full b L t) (shortTest b L t) := by
  obtain ⟨C,hC,h⟩ := approximation hb
  have hd := polyCost_pos hb
  let K := 2*(C+polyCost b)
  refine ⟨K,by unfold K; positivity,fun B => ?_⟩
  filter_upwards [h B,poly_energy hb,brief_core b,eventually_gt_atTop 0]
    with L he hL hs hp t ht
  have hw := one_le_width hp
  have hw' := width_pos hp
  have hh := he t ht
  have hc : C ≤ K := by unfold K; linarith
  have hc' : polyCost b ≤ K := by unfold K; linarith
  have h₀ : C*Q b L^2/L ≤ C*Q b L^2*width L := by
    exact (div_le_self (by positivity) (by exact_mod_cast hp)).trans
      (le_mul_of_one_le_right (by positivity) hw)
  have hf : energy (Q b L) (full b L t) ≤ polyCost b * Q b L^2 * width L :=
    hL _ (Subset.refl _) t
  have h₁ : energy (Q b L) (full b L t - 0) ≤ polyCost b * Q b L^2 * width L :=
    by simpa using hf
  have hz := (energy_approx _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hh.trans h₀) h₁) zero_le_two)
  rw [sub_zero] at hz
  have h₂ : polyCost b * Q b L^2 * width L ≤ K * Q b L^2 * width L := by gcongr
  exact ⟨hh.trans (div_le_div₀ (by have := Q_pos b L; unfold K; positivity)
    (by gcongr) hw' (width_le hp)),hz.trans_eq (by unfold K; ring),hf.trans h₂,
    (hL _ hs t).trans h₂⟩

theorem corr_error (hW : 0 < V) (hC : 0 ≤ C)
    (hF : energy U F ≤ C*U^2/V) (hG : energy U G ≤ C*U^2*V) : ‖corr U F G‖ ≤ C*U^2 := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (corr_cauchy ..).trans ((mul_le_mul hF hG (energy_nn ..)
    (by positivity)).trans_eq (by field_simp))

theorem corr_flip (U : ℝ) (F G : Family) : ‖corr U F G‖ = ‖corr U G F‖ := by
  rw [← Complex.norm_conj (corr U G F)]
  simp only [corr,map_sum,map_mul,Complex.conj_conj,mul_comm]


end Mix

end
end EHWindow
