module

public import Windows.Tuples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

open scoped ArithmeticFunction.Omega
open DirichletCharacter
variable {q r : ℕ} {R : ℝ}

/-! # Bound the effect of deleting relations for any primitive coefficients -/

theorem union_removal [NeZero q] {p v : ℝ} {a : Slots r → DC q → ℂ}
    (hz : ∀ i χ, ¬ χ.IsPrimitive → a i χ = 0)
    (h : FTBound a p v) (hp : 0 ≤ p) (hv : 0 ≤ v) (N : ℕ) (hR : 0 ≤ R) :
    ‖(∑ x : Slots r → DC q, ∏ i, a i (x i)) -
      ∑ x ∈ kept r q N R, ∏ i, a i (x i)‖ ≤
      relationLoss r q N R * p ^ (2*r-1) * v := by
  let C := (forbidden (Slots r) q N R).biUnion id
  have he : kept r q N R ⊆ univ \ C := fun x hx =>
    Finset.mem_sdiff.mpr ⟨mem_univ _,(free_iff x).mp (mem_kept.mp hx).2⟩
  have ht : ∑ x ∈ kept r q N R, ∏ i, a i (x i) =
      ∑ x ∈ univ \ C, ∏ i, a i (x i) := by
    refine sum_subset he ?_
    intro x hx hh
    have hu : ¬ ∀ i, (x i).IsPrimitive :=
      fun h => hh (mem_kept.mpr ⟨h,(free_iff x).mpr (Finset.mem_sdiff.mp hx).2⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hu
    exact prod_eq_zero (mem_univ i) (hz i _ hi)
  rw [ht,sum_sdiff_eq_sub (subset_univ C),sub_sub_cancel]
  have hD : 0 ≤ choices q N R := by unfold choices; positivity
  have he' := coset_union h hp hv hD (forbidden (Slots r) q N R)
    (fun _ h' => forbidden_thin h')
  rw [slots_card,card_DC] at he'
  exact he'.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (expense_mono (forbidden_card _ q N R) le_rfl)) (by positivity)).trans_eq
      (by unfold relationLoss;ring))

end
end EHWindow.Short
