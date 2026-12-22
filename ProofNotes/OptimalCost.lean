module

public import ProofNotes.Sharpness
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open Complex (I)
variable {b t H U u σ : ℝ} {L : ℕ} {z : ℂ}

private theorem unit_pow_iff {r : ℝ} (hr : 0 < r) (hL : 0 < L) :
    r^L ≤ 1 ↔ r ≤ 1 := by
  exact ⟨fun h => le_of_not_gt fun hm => not_lt_of_ge h (one_lt_pow₀ hm hL.ne'),
    fun h => pow_le_one₀ hr.le h⟩

/-- An allowed cost that may lose an arbitrary fixed power of the logarithm. -/
def PolyCost (P : ℝ → Prop) (b H U : ℝ) (t : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ L : ℕ in atTop,
    CostBound P b H U L (t L) (C*(L:ℝ)^k)

private theorem poly_iff {r : ℝ} (hr : 0 < r) :
    (∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ L : ℕ in atTop, r^L ≤ C*(L:ℝ)^k) ↔ r ≤ 1 := by
  constructor
  · rintro ⟨C,_,k,h⟩
    by_contra! hgt
    have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hgt).const_mul C
    rw [mul_zero] at ht
    obtain ⟨n,h₁,h₂⟩ := (h.and (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    change C*((n:ℝ)^k / r^n) < 1 at h₂
    rw [← mul_div_assoc,div_lt_one (pow_pos hr n)] at h₂
    exact (not_lt_of_ge h₁) h₂
  · intro h
    exact ⟨1,zero_lt_one,0,Eventually.of_forall fun L =>
      by simpa only [pow_zero,mul_one] using pow_le_one₀ (n:=L) hr.le h⟩

private theorem scale_iff {r C A : ℝ} (hr : 0 < r) (hC : 0 < C) (hL : 0 < L) :
    r^L ≤ C*(L:ℝ)^A ↔
      (L:ℝ)*Real.log r ≤ Real.log C + A*Real.log L := by
  rw [← Real.log_le_log_iff (pow_pos hr _) (by positivity),
    Real.log_pow,Real.log_mul hC.ne' (by positivity),Real.log_rpow (by positivity)]

theorem strip_unit_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) (hL : 0 < L) :
    CostBound inStrip b H U L t 1 ↔ edge b ≤ H := by
  rw [strip_cost_iff hb hH hU, unit_pow_iff (rate_pos (z:=point 1 H) hb (by norm_num) (by norm_num)) hL,
    right_crossing hb hH]

theorem strip_poly_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) (τ : ℕ → ℝ) :
    PolyCost inStrip b H U τ ↔ edge b ≤ H := by
  simp only [PolyCost,strip_cost_iff hb hH hU]
  rw [poly_iff (rate_pos (z:=point 1 H) hb (by norm_num) (by norm_num)), right_crossing hb hH]

theorem strip_scale_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U)
    {C A : ℝ} (hC : 0 < C) (hL : 0 < L) :
    CostBound inStrip b H U L t (C*(L:ℝ)^A) ↔
      (L:ℝ)*Real.log (rate b (point 1 H)) ≤ Real.log C + A*Real.log L := by
  rw [strip_cost_iff hb hH hU, scale_iff (rate_pos (z:=point 1 H) hb (by norm_num) (by norm_num)) hC hL]

theorem middle_unit_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) (hL : 0 < L) :
    CostBound inMiddle b H U L t 1 ↔ line b ≤ H := by
  rw [middle_cost_iff hb hH hU, unit_pow_iff (rate_pos (z:=point (1/2) H) hb (by norm_num) (by norm_num)) hL,
    middle_crossing hb hH]

theorem middle_poly_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U) (τ : ℕ → ℝ) :
    PolyCost inMiddle b H U τ ↔ line b ≤ H := by
  simp only [PolyCost,middle_cost_iff hb hH hU]
  rw [poly_iff (rate_pos (z:=point (1/2) H) hb (by norm_num) (by norm_num)), middle_crossing hb hH]

theorem middle_scale_iff (hb : Admissible b) (hH : 0 ≤ H) (hU : H < U)
    {C A : ℝ} (hC : 0 < C) (hL : 0 < L) :
    CostBound inMiddle b H U L t (C*(L:ℝ)^A) ↔
      (L:ℝ)*Real.log (rate b (point (1/2) H)) ≤ Real.log C + A*Real.log L := by
  rw [middle_cost_iff hb hH hU, scale_iff (rate_pos (z:=point (1/2) H) hb (by norm_num) (by norm_num)) hC hL]

end
end EHWindow.Short
