module

public import ProofNotes.Endpoints
public import Windows.Divisors
public import Windows.LogPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open scoped ArithmeticFunction
variable {x u C : ℝ} {k q : ℕ}

/-! The real supremum and the maximum restricted to integer endpoints
can differ. Their estimates at logarithmic savings are equivalent. -/

def discreteMax (x : ℝ) (q : ℕ) :=
  (range (⌊x⌋₊+1)).sup' (by simp) fun k => sharpMax k q

theorem discrete_le_sup (hx : 0 ≤ x) (q : ℕ) :
    discreteMax x q ≤ sharpSup x q := by
  rw [discreteMax,sup'_le_iff]
  intro k hk
  exact sharp_le_sup q ⟨Nat.cast_nonneg k,(Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp
    (mem_range.mp hk))⟩

/-- Rounding down costs at most one unit divided by the totient. -/
theorem rounding (hx : 0 ≤ x) (q : ℕ) :
    sharpSup x q ≤ discreteMax x q + 1 / φ q := by
  rw [finite_endpoints hx]
  intro k hk a
  have he : |Δ k a| ≤ discreteMax x q :=
    (Δ_le _ a).trans (le_sup' (fun n : ℕ => sharpMax n q) hk)
  have hc := div_le_div_of_nonneg_right
    (show min x ((k:ℝ)+1) - k ≤ 1 by linarith [min_le_right x ((k:ℝ)+1)]) (φ_nn q)
  refine ⟨(le_abs_self _).trans (he.trans (le_add_of_nonneg_right
    (div_nonneg zero_le_one (φ_nn _)))),?_⟩
  unfold lastValue
  linarith [(neg_le_abs _).trans he]

/-- Every subset of the moduli is allowed. -/
theorem rounding_sum (hx : 0 ≤ x) (hU : 1 ≤ u) {S : Finset ℕ}
    (hs : S ⊆ moduli u) :
    (∑ q ∈ S, sharpSup x q) ≤ (∑ q ∈ S, discreteMax x q) + (1+Real.log u)^2 := by
  refine (sum_le_sum (s:=S) fun q _ => rounding hx q).trans ?_
  rw [sum_add_distrib]
  exact add_le_add le_rfl (φ_sum_le hU hs)

private theorem logarithmic_margin (θ A : ℝ) (hθ : 0 ≤ θ) :
    ∀ᶠ x : ℝ in atTop, (1+Real.log (x^θ))^2 ≤ x * Real.log x ^ (-A) := by
  filter_upwards [power_beats_log zero_lt_one ((1+θ)^2) (2+A),
    eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with y hm hy hL
  have hp := Real.log_pos hy
  rw [Real.log_rpow (by linarith)]
  calc
    _ ≤ ((1+θ)*Real.log y)^2 := by gcongr; linarith
    _ = ((1+θ)^2*Real.log y^(2+A))*Real.log y^(-A) := by
      rw [mul_pow,mul_assoc,← Real.rpow_add hp,add_neg_cancel_right,Real.rpow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using hm) (by positivity)

/-- The integer reading of the maximum in §5 gives the same
    asymptotic property for every fixed nonnegative level. -/
theorem integer_iff {θ : ℝ} (hθ : 0 ≤ θ) :
    MaximalAt θ ↔
      LogEstimate (fun x => ∑ q ∈ moduli (x^θ), discreteMax x q) := by
  constructor
  · intro hm A hA
    obtain ⟨C,hC,h⟩ := hm A hA
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eventually_ge_atTop 0] with y he hy
    exact (sum_le_sum fun q _ => discrete_le_sup hy q).trans he
  · intro hm A hA
    obtain ⟨C,hC,h⟩ := hm A hA
    refine ⟨C+1,by linarith,?_⟩
    filter_upwards [h,logarithmic_margin θ A hθ,eventually_ge_atTop 1] with y he hl hy
    refine (rounding_sum (by linarith : 0 ≤ y) (Real.one_le_rpow hy hθ)
      (Subset.refl _)).trans ?_
    exact (add_le_add he hl).trans_eq (by ring)

end
end EHWindow.Short
