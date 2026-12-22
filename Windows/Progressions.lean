module

public import Windows.MellinTest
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
variable {b t a u : ℝ} {q n L : ℕ} {χ : DC q} {s : ℂ}


/-! # Sharp and weighted errors over the reduced classes

The max over classes is inside the modulus sum. `MaxLevel` permits
the upper endpoint to be chosen separately for each modulus. -/

def mark (a : UnitClass q) (n : ℕ) : ℝ := if a.val = n then 1 else 0

def Δ (y : ℝ) (a : UnitClass q) : ℝ :=
  (∑ n ∈ moduli y, mark a n * Λ n) - y / φ q

def sharpMax (y : ℝ) (q : ℕ) := maxNorm (fun a : UnitClass q => (Δ y a : ℂ))

def PointLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ x : ℝ in atTop,
    ∑ q ∈ moduli (x^θ), sharpMax x q ≤ x * Real.log x ^ (-A)

def EH : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → PointLevel (1-δ)

def MaxLevel (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ x : ℝ in atTop, ∀ y : ℕ → ℝ,
    (∀ q ∈ moduli (x^θ), y q ∈ Set.Icc 0 x) →
    ∑ q ∈ moduli (x^θ), sharpMax (y q) q ≤ x * Real.log x ^ (-A)

def D (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) : ℂ :=
  (∑' n : ℕ, (mark a n : ℂ) * primeTerm b L t n) - pole b L t / φ q

def Dmax (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) := maxNorm (D (q:=q) b L t)

def Dsum (b : ℝ) (U : ℕ → ℝ) (L : ℕ) (t : ℝ) :=
  ∑ q ∈ moduli (U L), Dmax b L t q

def Weighted (b : ℝ) (U : ℕ → ℝ) := Saves X (Dsum b U)

def low (b : ℝ) (L : ℕ) := X L ^ (1/2 + d b/4)

theorem low_pos (b : ℝ) (L : ℕ) : 0 < low b L := Real.rpow_pos_of_pos (X_pos _) _

theorem low_le_Q (hb : Admissible b) : ∀ᶠ L in atTop, low b L ≤ Q b L :=
  Xpow_le_Q (by linarith [hb.d_lt,hb.2])

theorem max_implies_point {θ : ℝ} (h : MaxLevel θ) : PointLevel θ := by
  intro A hA
  filter_upwards [h A hA,eventually_ge_atTop 0] with x hx h0
  exact hx (fun _ => x) (fun _ _ => ⟨h0,le_rfl⟩)

theorem mark_nn (a : UnitClass q) (n : ℕ) : 0 ≤ mark a n := by
  unfold mark
  split <;> norm_num

theorem mark_le (a : UnitClass q) (n : ℕ) : mark a n ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem mark_norm (a : UnitClass q) (n : ℕ) (z : ℂ) :
    ‖(mark a n:ℂ)*z‖ ≤ ‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mark_nn ..)]
  exact mul_le_of_le_one_left (norm_nonneg _) (mark_le ..)

@[simp] theorem mark_one (a : UnitClass 1) (n : ℕ) : mark a n = 1 :=
  ite_eq_left (Subsingleton.elim _ _)

theorem sharpMax_nn (x : ℝ) (q : ℕ) : 0 ≤ sharpMax x q := maxNorm_nn _
theorem Dmax_nn (b : ℝ) (L : ℕ) (t : ℝ) (q : ℕ) : 0 ≤ Dmax b L t q := maxNorm_nn _
theorem Dsum_nn (b : ℝ) (U : ℕ → ℝ) (L : ℕ) (t : ℝ) : 0 ≤ Dsum b U L t :=
  sum_nonneg fun _ _ => Dmax_nn ..

theorem Δ_le (x : ℝ) (a : UnitClass q) : |Δ x a| ≤ sharpMax x q := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  exact norm_le_maxNorm (fun a : UnitClass q => (Δ x a:ℂ)) a

theorem sharpMax_le {x c : ℝ} : sharpMax x q ≤ c ↔ ∀ a : UnitClass q, |Δ x a| ≤ c := by
  simp only [sharpMax,maxNorm_le,Complex.norm_real,Real.norm_eq_abs]

theorem D_le (b : ℝ) (L : ℕ) (t : ℝ) (a : UnitClass q) :
    ‖D b L t a‖ ≤ Dmax b L t q := norm_le_maxNorm _ _

theorem Weighted.mono {U V : ℕ → ℝ} (h : Weighted b V)
    (hu : ∀ᶠ L : ℕ in atTop, U L ≤ V L) : Weighted b U :=
  Saves.mono h (fun _ _ => hu.mono fun _ hl _ _ =>
    sum_le_sum_of_subset_of_nonneg (moduli_mono hl) (fun _ _ _ => Dmax_nn ..))

end
end EHWindow
