module

public import Direct.Pairs
public import Windows.Example
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open scoped Real Classical ComplexConjugate Topology
noncomputable section
namespace EHWindow.Direct
@[expose] public section


theorem example_fixed :
    T (1/100) < 2.35 ∧ (PairEstimate (1/100) → MaximalAt 0.98434) :=
  ⟨half_example,fun h => maximalAt_iff.mpr (pair_sufficient
    (by norm_num [Admissible]) (pairEstimate_iff.mp h) _ (by linarith [level_example.1]))⟩

end
end EHWindow.Direct
