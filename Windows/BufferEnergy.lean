module

public import Windows.BandEnergy
public import Windows.Trim
public import Windows.PrimeProfiles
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

/-! # Mean square approximation up to X^1.3 -/

theorem in_buffer (hb : Admissible b) :
    ∀ᶠ L : ℕ in atTop, ∀ S ⊆ moduli (buffer L), ∀ f : ℕ → ℂ,
      energy (Q b L) (poly S f) ≤ 32*Q b L^2*mass S f := by
  filter_upwards [buffer_le hb,(tends_Q hb).eventually (eventually_ge_atTop 1)]
    with L hh hq S hs f
  exact sieve_short hq (fun _ hn => (mem_moduli.mp (hs hn)).2.trans hh) f

theorem buffer_energy (hb : Admissible b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ t : ℝ,
      energy (Q b L) (poly (moduli (buffer L)) (exactCoeff b L t) - full b L t) ≤
        C*Q b L^2/L := by
  obtain ⟨C,hC,h⟩ := normal_mass hb
  have hc := front_pos hb
  refine ⟨64*(C+10*front b),by positivity,?_⟩
  filter_upwards [h,in_buffer hb,remote_mass hb,powers_mass hb]
    with L hL he h₁ h₂ t
  let g := gaussianCoeff b L t
  let G := poly (moduli (buffer L)) g
  let H := poly (middle b L) g
  have hq : 0 ≤ 32*Q b L^2 := by positivity
  have ha : energy (Q b L) (poly (moduli (buffer L)) (exactCoeff b L t) - G) ≤
      32*Q b L^2*(C/L) := by
    unfold G
    rw [← poly_sub]
    exact (he _ (Subset.refl _) _).trans (mul_le_mul_of_nonneg_left (hL t) hq)
  have he₁ : energy (Q b L) (G-H) ≤ 32*Q b L^2*(4*front b/L) := by
    unfold G H
    rw [poly_sdiff (middle_buffer hb L)]
    exact (he _ sdiff_subset _).trans (mul_le_mul_of_nonneg_left (h₁ t) hq)
  have he₂ : energy (Q b L) (H-full b L t) ≤ 32*Q b L^2*(front b/L) := by
    unfold H full
    rw [← gaussian_poly,poly_sdiff (core_middle b L)]
    exact (he _ (sdiff_subset.trans (middle_buffer hb L)) _).trans
      (mul_le_mul_of_nonneg_left (h₂ t) hq)
  refine (energy_approx _ _ G _).trans ?_
  have h₃ := (energy_approx _ G H (full b L t)).trans
    (mul_le_mul_of_nonneg_left (add_le_add he₁ he₂) zero_le_two)
  exact (mul_le_mul_of_nonneg_left (add_le_add ha h₃) zero_le_two).trans_eq (by ring)


end Mix

end
end EHWindow
