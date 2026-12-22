module

public import Windows.NormalAverage
public import Windows.AsymptoticSieve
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

variable {b t s w x y u v a c C D B U V : ℝ} {L j n M m p q N r : ℕ}
variable {S T : Finset ℕ}

/-! # The Gaussian coefficients at a prescribed height -/

def core (b : ℝ) (L : ℕ) := primes (lo b L) (hi b L)
def brief (b : ℝ) (L : ℕ) := primes (atZ b L (-2)) (atZ b L (-1))

def cis (x : ℝ) : ℂ := Complex.exp (-(x*I))

def base (L p : ℕ) := Real.log p / (width L * Real.sqrt p)
def height (b : ℝ) (L : ℕ) (p : ℕ) := width L * z b L p
def gCoeff (b : ℝ) (L : ℕ) (t : ℝ) (p : ℕ) : ℂ :=
  (↑(base L p * bell (ν b) (z b L p)):ℂ) * cis (t * height b L p)

def front (b : ℝ) := 1/(2*π*ν b)

theorem front_pos (hb : Admissible b) : 0 < front b := by
  have := hb.ν_pos
  unfold front
  positivity

theorem mem_core : p ∈ core b L ↔ p.Prime ∧ (p:ℝ) ∈ Set.Ioc (lo b L) (hi b L) :=
  mem_primes (lo_pos ..).le (hi_pos ..).le

theorem mem_brief : p ∈ brief b L ↔ p.Prime ∧ (p:ℝ) ∈ Set.Ioc (atZ b L (-2)) (atZ b L (-1)) :=
  mem_primes (atZ_pos ..).le (atZ_pos ..).le

theorem brief_core (b : ℝ) : ∀ᶠ L : ℕ in atTop, brief b L ⊆ core b L := by
  filter_upwards [radius_tends.eventually (eventually_ge_atTop 2)] with L hL p hp
  obtain ⟨h,h₁,h₂⟩ := mem_brief.mp hp
  rw [mem_core,← atZ_lo,← atZ_hi]
  exact ⟨h,(atZ_mono b L (by linarith : -radius L ≤ -2)).trans_lt h₁,
    h₂.trans (atZ_mono b L (by linarith))⟩

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by simp [cis,Complex.norm_exp]

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  rw [cis,cis,cis,← Complex.exp_add]
  push_cast
  ring_nf

theorem cis_sub (x y : ℝ) : cis (x-y) = cis x * conj (cis y) := by
  rw [cis,cis,cis,← Complex.exp_conj,← Complex.exp_add]
  simp only [map_neg,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring_nf

theorem base_sq (L p : ℕ) : base L p^2 = densityTerm L p := by
  rw [base,div_pow,mul_pow,width_sq,Real.sq_sqrt (Nat.cast_nonneg _),densityTerm]

theorem bell_sq (ha : 0 < a) (x : ℝ) :
    bell a x ^ 2 = 1/(2*π*a) * Real.exp (-(2/a/2)*x^2) := by
  rw [bell,div_pow,Real.sq_sqrt (by positivity),sq,← Real.exp_add,
    show -x^2/(2*a)+ -x^2/(2*a) = -(2/a/2)*x^2 by ring]
  ring

theorem normalTerm_as (a w x : ℝ) :
    normalTerm a w x = (Real.exp (-(a/2)*x^2):ℂ)*cis (w*x) := by
  rw [normalTerm,cis,Complex.ofReal_exp]
  push_cast
  ring_nf

theorem coeff_product (hb : Admissible b) (L p : ℕ) (t s : ℝ) :
    gCoeff b L t p * conj (gCoeff b L s p) =
      (front b : ℂ)*((densityTerm L p:ℂ)*normalTerm (2/ν b) (width L*(t-s)) (z b L p)) := by
  rw [gCoeff,gCoeff,map_mul,Complex.conj_ofReal,
    mul_mul_mul_comm,← Complex.ofReal_mul,← sq,mul_pow,base_sq,bell_sq hb.ν_pos,
    ← cis_sub,normalTerm_as,show t*height b L p - s*height b L p =
      width L*(t-s)*z b L p by unfold height; ring]
  unfold front
  push_cast
  ring

theorem coeff_mass (hb : Admissible b) (L p : ℕ) (t : ℝ) :
    ‖gCoeff b L t p‖^2 = front b * densityTerm L p *
      Real.exp (-(2/ν b/2)*z b L p^2) := by
  rw [gCoeff,norm_mul,cis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    base_sq,bell_sq hb.ν_pos]
  unfold front
  ring


end Mix

end
end EHWindow
