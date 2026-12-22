module

public import Direct.Mass
public import Windows.ImpliedConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

variable {r : ℕ} {b α θ δ : ℝ}

/-! The loss before any logarithmic saving described just after Theorem 2.2. -/

/-- The factor in §2 has a precise exponent when measured in powers of X. -/
theorem exponent_identity (b : ℝ) (r L : ℕ) :
    Real.log (Q b L^(2*r) / X L^r) =
      (r:ℝ)*(1-2*b)*L-2*r*gap L := by
  rw [Real.log_div (pow_pos (Q_pos _ _) _).ne' (pow_pos (X_pos _) _).ne',
    Real.log_pow,Real.log_pow,log_Q,log_X]
  push_cast
  ring

/-- At every height and for any choice of classes the absolute mass
    divided by X^r beats X^δ times every fixed power of L for δ below
    r(1-2b). Restricting to the upper half of the band already suffices. -/
theorem absolute_loss (hb : Admissible b) (hr : 0 < r)
    (ha : 0 < α) (hθ : α < θ) (hδ : δ < (r:ℝ)*(1-2*b))
    {K : ℝ} (hK : 0 < K) (B D : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ t : ℝ, |t| ≤ (L:ℝ)^B → ∀ z : ∀ q : ℕ, UnitClass q,
      K * X L^r * X L^δ * (L:ℝ)^D < Mix.mass r α θ b L t z := by
  obtain ⟨c,hc,h⟩ := Direct.mass_lower hb hr
  have hp : (0:ℝ) < 2*r := by positivity
  obtain ⟨u,hu,hu'⟩ := exists_between (show ((r:ℝ)+δ)/(2*r) < 1-b from
    (div_lt_iff₀ hp).mpr (by linarith))
  have hg : 0 < u*(2*r)-(r:ℝ)-δ := by linarith [(div_lt_iff₀ hp).mp hu]
  filter_upwards [h α θ ha hθ B,Xpow_le_Q hu',eventually_real 1,
    le_Xpow hg ((K+1)/c) D] with L hm hq hL hk t ht z
  have hx := X_pos L
  have hl : 0 < (L:ℝ) := by linarith
  have hf : 1 ≤ (L:ℝ)^((r:ℝ)/2) := Real.one_le_rpow hL (by positivity)
  have he : X L ^ (u*(2*r)-(r:ℝ)-δ) * X L^r * X L^δ = (X L^u)^(2*r) := by
    conv_lhs => arg 1; arg 2; rw [← Real.rpow_natCast]
    rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_mul_natCast hx.le]
    push_cast
    ring_nf
  calc
    _ < (K+1)*X L^r*X L^δ*(L:ℝ)^D := by gcongr; linarith
    _ = c * (((K+1)/c*(L:ℝ)^D)*X L^r*X L^δ) := by field_simp
    _ ≤ c * (X L ^ (u*(2*r)-(r:ℝ)-δ)*X L^r*X L^δ) := by gcongr
    _ = c*(X L^u)^(2*r) := by rw [he]
    _ ≤ c*Q b L^(2*r)*(L:ℝ)^((r:ℝ)/2) := by
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) hc.le).trans
        (le_mul_of_one_le_right (mul_nonneg hc.le (pow_pos (Q_pos ..) _).le) hf)
    _ ≤ _ := hm t ht z

/-- The version of the test with absolute values inside, even on the
    upper half of the band, fails for every choice of residue classes. -/
theorem no_absolute_test (hb : Admissible b) (hr : 0 < r)
    (ha : 0 < α) (hθ : α < θ) (z : ℕ → ℝ → ∀ q : ℕ, UnitClass q) :
    ¬ GridEstimate (fun L => X L^r) (fun L t => Mix.mass r α θ b L t (z L t)) := by
  intro h
  obtain ⟨K,hK,hm⟩ := h 1 1 zero_lt_one zero_lt_one
  have hδ : 0 < (r:ℝ)*(1-2*b) := mul_pos (by positivity) (by linarith [hb.2])
  obtain ⟨L,h₁,h₂⟩ := (hm.and (absolute_loss hb hr ha hθ hδ hK 1 (-1))).exists
  have ht : (0:ℝ) ∈ Grid L 1 := mem_grid.mpr ⟨0,by simp; positivity,by simp⟩
  have hi := h₂ 0 (by rw [abs_zero]; positivity) (z L 0)
  rw [Real.rpow_zero,mul_one] at hi
  exact not_lt_of_ge (h₁ 0 ht) hi

end
end EHWindow.Short
