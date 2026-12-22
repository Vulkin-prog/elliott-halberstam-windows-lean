module

public import Direct.Exclusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section

variable {q k L r : ℕ} {a t α θ b u v : ℝ}
/-! # The tuple criterion by the original route -/

theorem retained_primitive (hb : Admissible b) :
    primitiveTest b (fun L => moduli (Q b L)) ↔ primitiveTest b (retained b) := by
  refine ⟨fun h => primitive_subset h (retained_subset b),fun h => ?_⟩
  let S := fun L => moduli (Q b L) ∩ exceptional L
  have he : primitiveTest b S := exceptional_primitive hb (primitive_bound hb)
    (fun _ => inter_subset_right) (fun _ => inter_subset_left)
  refine primitive_subset (primitive_union h (primitive_union (low_primitive hb) he)) ?_
  intro L q hq
  by_cases hl : (q:ℝ) ≤ low b L
  · exact mem_union_right _ (mem_union_left _
      (mem_moduli.mpr ⟨(mem_moduli.mp hq).1,hl⟩))
  by_cases hR : Regular L q
  · exact mem_union_left _ (mem_filter.mpr ⟨hq,lt_of_not_ge hl,hR⟩)
  exact mem_union_right _ (mem_union_right _
    (mem_inter.mpr ⟨hq,mem_filter.mpr ⟨moduli_mono (Q_le_X hb L) hq,hR⟩⟩))

theorem pair_iff_many (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    PairCondition b ↔ ManyCondition r α θ b := by
  refine (pair_iff_primitive hb (Eventually.of_forall fun _ => Subset.refl _)).trans ?_
  exact (retained_primitive hb).trans ((lemma_7_1 hb (Eventually.of_forall
    (retained_subset b)) hr).trans (exclusion_equiv hb hr ha hθ))

theorem many_sufficient (hb : Admissible b) (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    (h : ManyCondition r α θ b) :
    ∀ x, x < level b → MaxLevel x :=
  pair_sufficient hb ((pair_iff_many hb hr ha hθ).mpr h)

/-- Theorem 2.1 for any fixed positive r and 0 < α < θ. -/
theorem theorem_2_1 (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    EH ↔ ∀ b, Admissible b → ManyCondition r α θ b := by
  rw [theorem_1_1]
  exact forall_congr' fun _ => forall_congr' fun hb => pair_iff_many hb hr ha hθ

theorem many_sequence (hr : 0 < r) (ha : 0 < α) (hθ : α < θ)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (hb : ∀ n, Admissible (β n)) :
    EH ↔ ∀ n, ManyCondition r α θ (β n) :=
  (pairs_sequence ht hb).trans (forall_congr' fun n => pair_iff_many (hb n) hr ha hθ)

theorem many_often (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    EH ↔ ∃ᶠ b in 𝓝[>] (0:ℝ), ManyCondition r α θ b := by
  refine ⟨fun h => ?_,fun h => (maximal_of_often (P:=ManyCondition r α θ)
    (fun _ hb => many_sufficient hb hr ha hθ) h).point⟩
  exact ((near_levels (by norm_num : (0:ℝ)<1)).mono
    fun _ hb => (theorem_2_1 hr ha hθ).mp h _ hb.1).frequently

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

end
end EHWindow.Direct
