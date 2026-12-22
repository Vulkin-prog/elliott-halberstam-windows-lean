module

public import Windows.Progressions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

open scoped ArithmeticFunction
variable {b t x u θ A B C α σ : ℝ} {q n L r : ℕ}

/-! # The estimates with their implied constants

Uniformity on the grid means the same bound holds at every point
with one constant, with the height chosen before the sum over moduli.
Absorbing this constant below is useful in chains of estimates.
-/

def GridEstimate (x : ℕ → ℝ) (M : ℕ → ℝ → ℝ) : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ Grid L B, M L t ≤ C*x L*(L:ℝ)^(-A)

def LogEstimate (M : ℝ → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x : ℝ in atTop, M x ≤ C*x*Real.log x^(-A)

def ElliottHalberstam : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    LogEstimate (fun x => ∑ q ∈ moduli (x^(1-δ)), sharpMax x q)

theorem absorb_implied (hu : 1 ≤ u) (hC : C ≤ u) (hx : 0 ≤ x) (A : ℝ) :
    C*x*u^(-(max A 0 + 1)) ≤ x*u^(-A) := by
  have hp : 0 < u := by linarith
  rw [show -(max A 0 + 1) = -(max A 0)-1 by ring,Real.rpow_sub hp,Real.rpow_one,
    mul_comm C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hx
  refine (mul_le_mul_of_nonneg_right hC (by positivity)).trans ?_
  rw [mul_div_cancel₀ _ hp.ne']
  exact Real.rpow_le_rpow_of_exponent_le hu (neg_le_neg (le_max_left ..))

theorem gridEstimate_iff {x : ℕ → ℝ} {M : ℕ → ℝ → ℝ} (hx : ∀ L, 0 ≤ x L) :
    GridEstimate x M ↔ Saves x M := by
  constructor
  · intro h A B hB
    obtain ⟨C,_,hC⟩ := h (max A 0+1) B (by linarith [le_max_right A 0]) hB
    filter_upwards [hC,eventually_real C,eventually_real 1] with L he hl h1 t ht
    exact (he t ht).trans (absorb_implied h1 hl (hx L) A)
  · intro h A B _ hB
    exact ⟨1,zero_lt_one,by simpa only [one_mul] using h A B hB⟩

theorem logEstimate_iff {M : ℝ → ℝ} :
    LogEstimate M ↔ ∀ A : ℝ, 0 < A → ∀ᶠ x : ℝ in atTop, M x ≤ x*Real.log x^(-A) := by
  constructor
  · intro h A _
    obtain ⟨C,_,hC⟩ := h (max A 0+1) (by linarith [le_max_right A 0])
    filter_upwards [hC,Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_ge_atTop 0]
        with x he hl h1 hx
    exact he.trans (absorb_implied h1 hl hx A)
  · intro h A hA
    exact ⟨1,zero_lt_one,by simpa only [one_mul] using h A hA⟩

theorem elliottHalberstam_iff : ElliottHalberstam ↔ EH := by
  simp only [ElliottHalberstam,EH,PointLevel,logEstimate_iff]

end
end EHWindow
