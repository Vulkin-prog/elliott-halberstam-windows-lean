module

public import ProofNotes.Exclusions
public import ProofNotes.Pairs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Short
@[expose] public section

variable {r : ℕ} {α θ b H : ℝ}

/-! # The shorter window for all the signed tests in Theorem 2.1 -/

def Many (r : ℕ) (α θ H b : ℝ) :=
  GridEstimate (fun L => X L^r)
    (fun L t => ∑ q ∈ retained b L, manyMax r α θ H b L t q / φ q)

/-- Same retained moduli, order, conductor thresholds and primitive tuples.
There is no sign estimate assumed in the equivalence. -/
theorem Stable.transfer_many (h : Stable b H) (hb : Admissible b) (hr : 0 < r)
    (ha : 0 < α) (hθ : α < θ) : TupleEstimate r α θ b ↔ Many r α θ H b := by
  refine tupleEstimate_iff.trans ?_
  refine (Direct.exclusion_equiv hb hr ha hθ).symm.trans ?_
  refine (h.complete_iff hb (retained_subset b) hr).trans ?_
  exact (exclusion_equiv h hb hr ha hθ).trans
    (gridEstimate_iff (fun L => pow_nonneg (X_pos L).le r)).symm

theorem many_iff (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b)
    (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    TupleEstimate r α θ b ↔ Many r α θ H b :=
  (stable_line hb hu he).transfer_many hb hr ha hθ

theorem fixed_tests_short (hb : Admissible b) (hu : line b ≤ H) (he : H ≤ T b)
    (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    (Test H b ↔ Many r α θ H b) ∧ (Many r α θ H b → ∀ u, u < level b → MaximalAt u) := by
  obtain ⟨h,h'⟩ := Direct.fixed_tests hb hr ha hθ
  have hh := many_iff hb hu he hr ha hθ
  exact ⟨(test_iff hb hu he).symm.trans (h.trans hh),fun h₀ => h' (h.mpr (hh.mpr h₀))⟩

theorem tuple_family (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → line b ≤ w b ∧ w b ≤ T b) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Many r α θ (w b) b :=
  (Direct.tuple_criterion hr ha hθ).trans (forall_congr' fun b =>
    forall_congr' fun hb => many_iff hb (hw b hb).1 (hw b hb).2 hr ha hθ)

theorem tuple_sequence_short (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → line b ≤ w b ∧ w b ≤ T b)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (hb : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, Many r α θ (w (β n)) (β n) :=
  (Direct.tuple_sequence hr ha hθ ht hb).trans (forall_congr' fun n =>
    many_iff (hb n) (hw _ (hb n)).1 (hw _ (hb n)).2 hr ha hθ)

theorem tuples_edge (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Many r α θ (edge b) b :=
  (Direct.tuple_criterion hr ha hθ).trans (forall_congr' fun _ => forall_congr' fun hb =>
    (stable_edge hb le_rfl (edge_lt_T hb).le).transfer_many hb hr ha hθ)

theorem tuples_line (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Many r α θ (line b) b :=
  tuple_family hr ha hθ fun _ hb => ⟨le_rfl, (line_lt_edge hb).le.trans (edge_lt_T hb).le⟩

theorem many_strip_iff (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b)
    (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    TupleEstimate r α θ b ↔ Many r α θ H b :=
  (stable_edge hb hu he).transfer_many hb hr ha hθ

theorem strip_fixed_tests (hb : Admissible b) (hu : edge b ≤ H) (he : H ≤ T b)
    (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) :
    (Test H b ↔ Many r α θ H b) ∧ (Many r α θ H b → ∀ u, u < level b → MaximalAt u) := by
  obtain ⟨h,h'⟩ := Direct.fixed_tests hb hr ha hθ
  have hh := many_strip_iff hb hu he hr ha hθ
  exact ⟨(strip_iff hb hu he).symm.trans (h.trans hh),fun h₀ => h' (h.mpr (hh.mpr h₀))⟩

theorem strip_tuples (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → edge b ≤ w b ∧ w b ≤ T b) :
    ElliottHalberstam ↔ ∀ b, Admissible b → Many r α θ (w b) b :=
  (Direct.tuple_criterion hr ha hθ).trans (forall_congr' fun b =>
    forall_congr' fun hb => many_strip_iff hb (hw b hb).1 (hw b hb).2 hr ha hθ)

theorem strip_tuples_along (hr : 0 < r) (ha : 0 < α) (hθ : α < θ) {w : ℝ → ℝ}
    (hw : ∀ b, Admissible b → edge b ≤ w b ∧ w b ≤ T b)
    {β : ℕ → ℝ} (ht : Tendsto β atTop (𝓝 0)) (hb : ∀ n, Admissible (β n)) :
    ElliottHalberstam ↔ ∀ n, Many r α θ (w (β n)) (β n) :=
  (Direct.tuple_sequence hr ha hθ ht hb).trans (forall_congr' fun n =>
    many_strip_iff (hb n) (hw _ (hb n)).1 (hw _ (hb n)).2 hr ha hθ)

end
end EHWindow.Short
