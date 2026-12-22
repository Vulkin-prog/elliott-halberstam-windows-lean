module

public import Direct.Diagonal
public import Direct.Reverse
public import Windows.Printed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

open scoped ArithmeticFunction
open DirichletCharacter
variable {b t x y θ A B k σ : ℝ} {q n L r : ℕ} {χ : DC q}
variable {V : ℕ → ℝ} {S : ℕ → Finset ℕ}

/-! # The pair criterion by the original route -/

theorem weighted_iff_pair (hb : Admissible b) :
    Weighted b (Q b) ↔ pairTest b (fun L => moduli (Q b L)) :=
  (weighted_iff_primitive hb (Eventually.of_forall fun _ => le_rfl)).trans
    (pair_iff_primitive hb (Eventually.of_forall fun _ => Subset.refl _)).symm

theorem pair_necessary (hb : Admissible b) (h : EH) :
    pairTest b (fun L => moduli (Q b L)) :=
  (weighted_iff_pair hb).mp (weighted_Q hb h)

theorem pair_sufficient (hb : Admissible b) (h : PairCondition b) :
    ∀ θ, θ < level b → MaxLevel θ :=
  fun _ ht => proposition_5_1 hb ((weighted_iff_pair hb).mpr h) ht

theorem pairs_maximal (h : ∀ b, Admissible b → PairCondition b) : MaxEH :=
  maximal_of_often (P:=PairCondition) (fun _ => pair_sufficient)
    (((near_levels (by norm_num : (0:ℝ)<1)).mono fun b hb => h b hb.1).frequently)

/-- Theorem 1.1 at all window parameters. -/
theorem theorem_1_1 : EH ↔ ∀ b, Admissible b → PairCondition b :=
  ⟨fun h _ hb => pair_necessary hb h,fun h => (pairs_maximal h).point⟩

theorem pairs_sequence {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0))
    (ha : ∀ n, Admissible (β n)) :
    EH ↔ ∀ n, PairCondition (β n) := by
  refine ⟨fun h n => pair_necessary (ha n) h,fun h => ?_⟩
  exact (maximal_of_sequence (P:=PairCondition) (fun _ => pair_sufficient) ht
    (Eventually.of_forall (fun n => ⟨ha n,h n⟩)).frequently).point

theorem pairs_often : EH ↔ ∃ᶠ b in 𝓝[>] (0:ℝ), PairCondition b := by
  refine ⟨fun h => ?_,fun h => (maximal_of_often
    (P:=PairCondition) (fun _ => pair_sufficient) h).point⟩
  exact ((near_levels (by norm_num : (0:ℝ)<1)).mono fun _ hb => pair_necessary hb.1 h).frequently

theorem maximal_iff : MaxEH ↔ EH :=
  ⟨MaxEH.point,fun h => pairs_maximal (theorem_1_1.mp h)⟩

theorem pair_criterion : ElliottHalberstam ↔ ∀ b, Admissible b → PairEstimate b := by
  simp only [elliottHalberstam_iff,theorem_1_1,pairEstimate_iff]

theorem pair_sequence {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0))
    (ha : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, PairEstimate (β n) := by
  simp only [elliottHalberstam_iff,pairs_sequence ht ha,pairEstimate_iff]

theorem weighted_forward (hb : Admissible b) :
    (ElliottHalberstam → WeightedEstimate b (Q b)) ∧ WeightedEstimate b (low b) := by
  simp only [elliottHalberstam_iff,weightedEstimate_iff]
  exact proposition_4_1 hb

theorem weighted_reverse (hb : Admissible b) (h : WeightedEstimate b (Q b))
    (hθ : θ < level b) : MaximalAt θ :=
  maximalAt_iff.mpr (proposition_5_1 hb (weightedEstimate_iff.mp h) hθ)

theorem even_moment (hb : Admissible b) {S : ℕ → Finset ℕ}
    (hs : ∀ᶠ L in atTop, S L ⊆ moduli (Q b L)) (hr : 0 < r) :
    FirstEstimate b S ↔ CompleteEstimate b S r :=
  (gridEstimate_iff (fun L => (root_pos L).le)).trans
    ((lemma_7_1 hb hs hr).trans (gridEstimate_iff (fun L => pow_nonneg (X_pos L).le _)).symm)

theorem eh_maximal :
    ElliottHalberstam ↔ ∀ δ : ℝ, 0 < δ → δ < 1 → MaximalAt (1-δ) := by
  simp only [elliottHalberstam_iff,maximalAt_iff]
  exact ⟨fun h => pairs_maximal (theorem_1_1.mp h),MaxEH.point⟩

end
end EHWindow.Direct
