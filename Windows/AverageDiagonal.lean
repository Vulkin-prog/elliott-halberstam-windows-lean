module

public import Windows.HeightTelescope
public import Windows.BandCount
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

/-! # Replacing the exact diagonal by its density -/

theorem log_cost (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, 20 * width L * (1+Real.log (Q b L))^2 ≤ Q b L := by
  filter_upwards [le_Xpow (by norm_num : (0:ℝ)<0.7) 80 (↑(3:ℕ)),
    Xpow_le_Q (by linarith [hb.2] : 0.7 < 1-b),eventually_gt_atTop 0,
    (tends_Q hb).eventually (eventually_ge_atTop 1)] with L h hq hL hu
  rw [Real.rpow_natCast] at h
  refine le_trans ?_ (h.trans hq)
  have he := log_le_L (Q_pos b L) (Q_le_X hb _)
  have hw := width_nn L
  have hh : 1+Real.log (Q b L) ≤ 2*L := by
    linarith [show (1:ℝ) ≤ L by exact_mod_cast hL]
  have hl := Real.log_nonneg hu
  rw [show (80:ℝ)*L^3 = 20*L*(2*L)^2 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (width_le hL) (by norm_num))
    (pow_le_pow_left₀ (by positivity) hh _) (sq_nonneg _) (by positivity)

theorem diag_precision (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ p ∈ core b L,
      |Sieve.count (Q b L) p - density * Q b L^2| * width L ≤ Q b L^2 := by
  filter_upwards [log_cost hb,margin_lo hb 2 1,(tends_Q hb).eventually
    (eventually_ge_atTop 2),eventually_gt_atTop 0] with L h hh hq hL p hp
  have hw := width_pos hL
  have hu := Q_pos b L
  have he := diagonal_asymptotic hq p
  rw [div_sub' (show Q b L ^ 2 ≠ 0 by positivity),abs_div,abs_of_nonneg (sq_nonneg (Q b L)),
    mul_comm (Q b L^2)] at he
  have hp' := (mem_core.mp hp).2.1
  have hp₀ := (lo_pos b L).trans hp'
  rw [Real.rpow_one] at hh
  have h₁ : 1/(p:ℝ) ≤ 1/(2*width L) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [width_le hL])
  have h₂ : 10*(1+Real.log (Q b L))^2/Q b L ≤ 1/(2*width L) := by
    rw [div_le_div_iff₀ hu (by positivity)]
    linarith
  have h₃ : |Sieve.count (Q b L) p - density * Q b L^2| / Q b L ^ 2 ≤ 1/width L :=
    he.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  simpa only [one_mul] using (div_le_div_iff₀ (by positivity) hw).mp h₃

theorem product_le (hf : Controlled b L f) (hg : Controlled b L g) (p : ℕ) :
    ‖f p‖ * ‖g p‖ ≤ envelope b L p := by
  nlinarith [hf.le p,hg.le p,sq_nonneg (‖f p‖-‖g p‖)]

theorem diag_controlled (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖Sieve.diag (Q b L) (core b L) f g -
        (↑(density*Q b L^2):ℂ)*innerPrime (core b L) f g‖ ≤
        coefficientCost b*Q b L^2 := by
  filter_upwards [diag_precision hb,envelope_sum hb,eventually_gt_atTop 0]
    with L hh he hL f g hf hg
  have hw := width_pos hL
  apply le_of_mul_le_mul_right _ hw
  rw [Sieve.diag,innerPrime,mul_sum,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) hw.le).trans ?_
  rw [sum_mul]
  have h₁ := mul_le_mul_of_nonneg_right he (sq_nonneg (Q b L))
  rw [sum_mul] at h₁
  refine le_trans (sum_le_sum ?_) (h₁.trans_eq (by ring))
  intro p hp
  rw [mul_assoc,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,Complex.norm_conj,mul_right_comm,mul_comm (envelope b L p)]
  exact mul_le_mul (hh p hp) (product_le hf hg p)
    (by positivity) (by positivity)

def sieveCost (b : ℝ) := 23*stepCost b+coefficientCost b

theorem sieveCost_pos (hb : Admissible b) : 0 < sieveCost b := by
  unfold sieveCost
  have := stepCost_pos hb
  have := coefficientCost_pos hb
  positivity

theorem mixed_sieve (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ f g : ℕ → ℂ, Controlled b L f → Controlled b L g →
      ‖corr (Q b L) (poly (core b L) f) (poly (core b L) g) -
        (↑(density*Q b L^2):ℂ)*innerPrime (core b L) f g‖ ≤ sieveCost b * Q b L^2 := by
  filter_upwards [als_controlled hb,diag_controlled hb] with L h h' f g hf hg
  exact (norm_approx (h _ _ hf hg) (h' _ _ hf hg)).trans_eq (by unfold sieveCost; ring)


end Mix

end
end EHWindow
