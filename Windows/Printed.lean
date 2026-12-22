module

public import Windows.Supremum
public import Windows.ManyCriterion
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

/-! # The estimates in the notation of the paper

The quantifiers here include the implied constants. The final implications
have the literal supremum over all real upper endpoints, inside the sum.
-/

def PairEstimate (b : ℝ) :=
  GridEstimate X (fun L t => ∑ q ∈ moduli (Q b L), pairMax b L t q / φ q)

def TupleEstimate (r : ℕ) (α θ b : ℝ) :=
  GridEstimate (fun L => X L^r) (fun L t => ∑ q ∈ retained b L, manyMax r α θ b L t q / φ q)

def WeightedEstimate (b : ℝ) (U : ℕ → ℝ) := GridEstimate X (Dsum b U)

def FirstEstimate (b : ℝ) (S : ℕ → Finset ℕ) :=
  GridEstimate root (fun L t => ∑ q ∈ S L, Pmax b L t q / φ q)

def CompleteEstimate (b : ℝ) (S : ℕ → Finset ℕ) (r : ℕ) :=
  GridEstimate (fun L => X L ^ r) (fun L t => ∑ q ∈ S L, Pmax b L t q ^ (2*r) / φ q)

theorem pairEstimate_iff : PairEstimate b ↔ PairCondition b :=
  gridEstimate_iff (fun L => (X_pos L).le)

theorem tupleEstimate_iff : TupleEstimate r α θ b ↔ ManyCondition r α θ b :=
  gridEstimate_iff (fun L => pow_nonneg (X_pos L).le _)

theorem weightedEstimate_iff {U : ℕ → ℝ} : WeightedEstimate b U ↔ Weighted b U :=
  gridEstimate_iff (fun L => (X_pos L).le)

theorem pair_criterion : ElliottHalberstam ↔ ∀ b, Admissible b → PairEstimate b := by
  simp only [elliottHalberstam_iff,theorem_1_1,pairEstimate_iff]

theorem pair_sequence {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0))
    (ha : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, PairEstimate (β n) := by
  simp only [elliottHalberstam_iff,pairs_sequence ht ha,pairEstimate_iff]

theorem tuple_criterion (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    ElliottHalberstam ↔ ∀ b, Admissible b → TupleEstimate r α θ b := by
  simp only [elliottHalberstam_iff,theorem_2_1 hr ha hθ,tupleEstimate_iff]

theorem tuple_sequence (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (hb : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, TupleEstimate r α θ (β n) := by
  simp only [elliottHalberstam_iff,many_sequence hr ha hθ ht hb,tupleEstimate_iff]

theorem fixed_tests (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    (PairEstimate b ↔ TupleEstimate r α θ b) ∧
    (PairEstimate b → ∀ u, u < level b → MaximalAt u) := by
  simp only [pairEstimate_iff,tupleEstimate_iff,maximalAt_iff]
  exact ⟨pair_iff_many hb hr ha hθ,pair_sufficient hb⟩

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
end EHWindow
