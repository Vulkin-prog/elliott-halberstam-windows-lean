module

public import Windows.ExclusionError
public import Windows.PairCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow
@[expose] public section

variable {q k L r : ℕ} {a t α θ b u v : ℝ}

/-! # Theorem 2.1, including the fixed-level implication

The upper bound θ < 1 is useful for the interpretation of the excluded
products. None of the equivalences require it.
-/

theorem primitive_subset {S T : ℕ → Finset ℕ}
    (h : primitiveTest b T) (hs : ∀ L, S L ⊆ T L) : primitiveTest b S := by
  apply h.mono
  exact fun _ _ => Eventually.of_forall fun L _ _ => sum_le_sum_of_subset_of_nonneg
    (hs L) fun _ _ _ => div_nonneg (Pmax_nn ..) (φ_nn _)

theorem primitive_union {S T : ℕ → Finset ℕ}
    (h : primitiveTest b S) (h' : primitiveTest b T) :
    primitiveTest b (fun L => S L ∪ T L) := by
  apply (Saves.add h h' (Eventually.of_forall fun L => (root_pos L).le)).mono
  refine fun _ _ => Eventually.of_forall fun L t _ => ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => div_nonneg (Pmax_nn ..) (φ_nn _))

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

end
end EHWindow
