module

public import ProofNotes.Endpoints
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

/-! Counterexample to "max" in Proposition 5.1. The problem persists
for a whole interval of right endpoints. -/

theorem initial_error (a : UnitClass 1) (hu : u < 2) :
    Δ u a = -u := by
  have he : ∑ n ∈ moduli u, mark a n * Λ n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    obtain ⟨hl,hh⟩ := mem_moduli.mp hn
    have hh' : n < 2 := by exact_mod_cast hh.trans_lt hu
    have : n = 1 := by omega
    rw [this,ArithmeticFunction.vonMangoldt_apply_one,mul_zero]
  rw [Δ,he]
  simp [φ]

theorem first_jump (a : UnitClass 1) (hu : 2 ≤ u) (hv : u < 3) :
    Δ u a = Real.log 2 - u := by
  have hm : moduli u = {1,2} := by
    ext n
    rw [mem_moduli,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hl,hh⟩
      have hh' : n < 3 := by exact_mod_cast hh.trans_lt hv
      omega
    · rintro (rfl|rfl) <;> norm_num <;> linarith
  rw [Δ,hm,sum_insert (by simp),sum_singleton,mark_one,mark_one,
    ArithmeticFunction.vonMangoldt_apply_one,ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [φ]

theorem jump_gap (hu : u ∈ Set.Icc 0 x) (hx : x < 2 + Real.log 2) :
    sharpMax u 1 < 2 := by
  obtain ⟨a,ha⟩ := maxNorm_eq (fun a : UnitClass 1 => (Δ u a:ℂ))
  rw [sharpMax,ha,Complex.norm_real,Real.norm_eq_abs]
  by_cases h : u < 2
  · rw [initial_error _ h,abs_neg,abs_of_nonneg hu.1]
    exact h
  · have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    rw [first_jump _ (le_of_not_gt h) (by linarith [hu.2])]
    exact abs_lt.mpr ⟨by linarith [hu.2],by linarith⟩

/-- At q=1 the supremum is two and is not attained anywhere in [0,x]
    for any 2 ≤ x < 2 + log 2. -/
theorem supremum_not_attained (h₀ : 2 ≤ x) (h₁ : x < 2 + Real.log 2) :
    sharpSup x 1 = 2 ∧ ¬ ∃ u ∈ Set.Icc 0 x, sharpMax u 1 = sharpSup x 1 := by
  have hsup : sharpSup x 1 = 2 := by
    apply le_antisymm
    · refine csSup_le ((Set.nonempty_Icc.mpr (show 0 ≤ x by linarith)).image _) ?_
      rintro _ ⟨y,hy,rfl⟩
      exact (jump_gap hy h₁).le
    · have h := lastValue_le (x:=x) (k:=1) (by simpa using (show 1 ≤ x by linarith))
        (1 : UnitClass 1)
      have hm : min x ((1:ℕ)+1:ℝ) = 2 := by norm_num; exact h₀
      rw [lastValue,initial_error _ (by norm_num),hm] at h
      norm_num [φ] at h
      exact h
  refine ⟨hsup,?_⟩
  rintro ⟨u,hu,he⟩
  exact (ne_of_lt (jump_gap hu h₁)) (he.trans hsup)

theorem example_two :
    sharpSup 2 1 = 2 ∧ ∀ u ∈ Set.Icc (0:ℝ) 2, sharpMax u 1 < 2 := by
  have hx : 2 < 2 + Real.log 2 := lt_add_of_pos_right _ (Real.log_pos (by norm_num))
  exact ⟨(supremum_not_attained le_rfl hx).1,fun _ hu => jump_gap hu hx⟩


/-- The excluded right endpoint in the previous example is exact. -/
theorem first_return :
    sharpMax (2 + Real.log 2) 1 = 2 ∧ sharpSup (2 + Real.log 2) 1 = 2 := by
  let x := 2+Real.log 2
  have hx : 2 ≤ x := le_add_of_nonneg_right (Real.log_pos (by norm_num)).le
  have hx' : x < 3 := by
    unfold x
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)]
  have he (a : UnitClass 1) : |Δ x a| = 2 := by
    rw [first_jump a hx hx',show Real.log 2 - x = -2 by unfold x; ring]
    norm_num
  have hm : sharpMax x 1 = 2 := le_antisymm
    (sharpMax_le.mpr fun a => (he a).le)
    ((he 1).symm.le.trans (Δ_le x (1 : UnitClass 1)))
  refine ⟨hm,le_antisymm ?_ (hm.symm.le.trans (sharp_le_sup 1 ⟨by linarith,le_rfl⟩))⟩
  refine csSup_le ((Set.nonempty_Icc.mpr (show 0 ≤ x by linarith)).image _) ?_
  rintro _ ⟨y,hy,rfl⟩
  rcases hy.2.eq_or_lt with rfl|hl
  · exact hm.le
  · exact (jump_gap (Set.right_mem_Icc.mpr hy.1) hl).le

end
end EHWindow.Short
